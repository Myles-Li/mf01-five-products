"""Rebuild the distinct-value (12,14) matrix. See REPRODUCE.md."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parents[1] / "supplement"
PY = [sys.executable, "-B"]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--rows", action="store_true",
                   help="also verify seven row identities (AVX-VNNI required)")
    p.add_argument("--matrix", type=Path, metavar="SCALAR_BIN",
                   help="reuse a previously rebuilt scalar.bin, checked by SHA-256")
    args = p.parse_args()
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        p.error("enable Python assertions")
    if os.name != "nt" or not shutil.which("cl.exe"):
        p.error("use an x64 MSVC developer shell on Windows")
    if any("NDEBUG" in os.environ.get(key, "") for key in ("CL", "_CL_")):
        p.error("enable C++ assertions")
    with tempfile.TemporaryDirectory(prefix="mf01_") as work:
        wd = Path(work)
        # Copy only source files at the top level and the two subtrees used here.
        for f in BASE.iterdir():
            if f.is_file() and f.suffix in (".py", ".cpp", ".hpp"):
                shutil.copyfile(f, wd / f.name)
        for folder in ("scalar168", "agent_cross/accelerate168"):
            shutil.copytree(BASE / folder, wd / folder)
        (wd / "tmp").mkdir()
        mat = Path("tmp/nonpar")

        def run(*cmd, **kwargs):
            print("+", *cmd, flush=True)
            return subprocess.run(cmd, cwd=wd, check=True,
                                  creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS, **kwargs)

        def build(name, src):
            run("cl.exe", "/nologo", "/O2", "/EHsc", "/std:c++17", "/arch:AVX2",
                "/D_CRT_SECURE_NO_WARNINGS", "/UNDEBUG", "/Fe:tmp\\" + name + ".exe", src)

        build("feval", "fronteval168.cpp")
        build("finterp", "interp168.cpp")
        build("sfib", "scalar_fibers168.cpp")
        build("ssmall", "scalar_small168.cpp")
        if args.rows:
            build("rsolve", "agent_cross/accelerate168/rsolve.cpp")
        meta, binary = mat / "scalar.meta", mat / "scalar.bin"
        if args.matrix:
            (wd / mat).mkdir()
            shutil.copyfile(BASE / "scalar168/scalar.meta", wd / meta)
            shutil.copyfile(args.matrix, wd / binary)
            print("Reusing scalar.bin. Matrix construction skipped.", flush=True)
        else:
            run(*PY, "nonpar168.py")
            shutil.copyfile(BASE / "scalar168/plan2.txt", wd / mat / "plan2.txt")
            run(*PY, "samples168.py")
            run(*PY, "interp168.py", "tmp/finterp.exe")
        if (wd / meta).read_bytes().split() != (BASE / "scalar168/scalar.meta").read_bytes().split():
            raise ValueError("matrix metadata differ from the reference")
        with (wd / binary).open("rb") as f:
            digest = hashlib.file_digest(f, "sha256").hexdigest()
        if digest != "e4df6dccc9ce3fcb0e609c87187e9c8edfdb1e89bc3c2a4f6ed796ff1d8765f9":
            raise ValueError("matrix fingerprint differs from the reference")
        print("Verified scalar.bin", digest)
        with (wd / mat / "sfib.log").open("wb") as out:
            run(wd / "tmp/sfib.exe", meta, binary, *map(str, range(13)), stdout=out)
        run(*PY, "prime168.py")
        run(*PY, "small_fixed168.py")
        if args.rows:
            # The last argument is the degree allowance. Never supply a truncation limit.
            run(wd / "tmp/rsolve.exe", "verify", meta, binary, "scalar168/final.coeff", "227")
        run(*PY, "terminal168.py", "scalar168/final.coeff", "2")
        run(*PY, BASE / "agent_gate/audit_terminal168.py", "scalar168/final.coeff",
            mat / "sfib.log", meta)
        run(*PY, "scalar168/check_small.py")
        print("Matrix and fibres checked. Seven row identities",
              "checked." if args.rows else "omitted. Use --rows to check them.")


if __name__ == "__main__":
    main()
