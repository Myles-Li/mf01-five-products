"""Build a manifest or validate a Git archive, without looking outside this checkout."""
import argparse
import hashlib
from pathlib import Path, PurePosixPath
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import verify

MANIFEST = "SHA256SUMS"


def validate(paths):
    if len(paths) != len({p.casefold() for p in paths}):
        raise ValueError("duplicate or case-colliding paths")
    for name in paths:
        path = PurePosixPath(name)
        if (not path.parts or ".." in path.parts or "\\" in name or ":" in name
                or path.is_absolute() or str(path) != name or "\n" in name
                or set(path.parts) & {".git", ".lake", "tmp", "__pycache__", ".venv"}
                or path.suffix.lower() in {".exe", ".dll", ".obj", ".pyc", ".olean"}):
            raise ValueError(f"unsafe or unexpected release path: {name}")
    verify.check_appendix(set(paths))
    verify.check_branch176(set(paths))


def manifest(paths, read):
    validate(paths)
    lines = []
    for name in sorted(paths):
        if name != MANIFEST:
            lines.append(hashlib.sha256(read(name)).hexdigest() + "  " + name + "\n")
    return "".join(lines).encode("ascii")


def write_manifest():
    def read(name):
        p = ROOT / name
        if p.is_symlink() or not p.resolve().is_relative_to(ROOT):
            raise ValueError(name)
        return p.read_bytes()

    tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
    names = tracked.decode("ascii").split("\0")[:-1]
    sub = "lean/branch176/"
    package = [name for name in names if name.startswith(sub)]
    required = {"README.md", "LICENSE", "lean-toolchain", "check.sh", "replay.ps1",
                "build.py", "bridge.py", "corner.py", "denoms.py", "general.py",
                "negative.py", "point.py", "slice.py", "system.py", "terminal.py",
                "regenerate.py", "inspect_inputs.py", MANIFEST}
    if not {sub + p for p in required}.issubset(package):
        raise ValueError("incomplete branch reproduction tools")
    if len(package) != 576:
        raise ValueError("unexpected branch inventory size for v1.2")
    nested = "".join(hashlib.sha256(read(p)).hexdigest() + "  " + p[len(sub):] + "\n"
                     for p in sorted(package) if p != sub + MANIFEST)
    (ROOT / sub / MANIFEST).write_bytes(nested.encode("ascii"))
    data = manifest(names, read)
    (ROOT / MANIFEST).write_bytes(data)
    print("Updated SHA256SUMS from tracked files. Stage both manifests and verify the archive.")


def check_zip(path):
    with zipfile.ZipFile(path) as archive:
        files = [p for p in archive.namelist() if not p.endswith("/")]
        prefixes = {p.partition("/")[0] for p in files}
        if len(prefixes) != 1:
            raise ValueError("expected one release folder")
        prefix = prefixes.pop() + "/"
        if prefix in ("/", "../", "./") or "\\" in prefix or ":" in prefix:
            raise ValueError("invalid archive root")
        names = [p.removeprefix(prefix) for p in files]
        expected = (ROOT / MANIFEST).read_bytes()
        actual = manifest(names, lambda name: archive.read(prefix + name))
        if actual != expected or archive.read(prefix + MANIFEST) != expected:
            raise ValueError("archive differs from the release manifest")
        print("PASS archive inventory and contents", len(names))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write-manifest", action="store_true",
                      help="run in the Git checkout after staging new files")
    mode.add_argument("--check-zip", type=Path, help="check a release ZIP against this version")
    opt = parser.parse_args()
    if opt.write_manifest:
        write_manifest()
    else:
        check_zip(opt.check_zip)
