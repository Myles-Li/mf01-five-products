"""Check a release or replay selected certificates. See REPRODUCE.md."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SUP = ROOT / "supplement"
LEAN = ROOT / "lean"


def check_list(root, listing):
    names = set()
    for line in listing.read_text(encoding="ascii").splitlines():
        digest, rel = line.split("  ", 1)
        f = root / rel
        if f.is_symlink() or not f.resolve().is_relative_to(root) or rel in names:
            raise ValueError(f"unexpected path in {listing.name}: {rel}")
        if sha256(f.read_bytes()).hexdigest() != digest:
            raise ValueError(f"hash mismatch: {rel}")
        names.add(rel)
    if not names:
        raise ValueError("empty checksum list")
    print(f"PASS {listing.name} ({len(names)} files)", flush=True)
    return names


def check_appendix(checked):
    # Explicit inventory, independent of the list of files found by the packager.
    sys.path.insert(0, str(SUP))
    from hankel27_inputs import check_inputs, required
    prefix = "supplement/cert_hankel27/"
    expected = {prefix + name for name in required() | {"SHA256SUMS"}}
    expected.update("supplement/" + name for name in (
        "hankel27_inputs.py", "audit_rhs27.py", "verify_ordinary27_hankel.py",
        "audit_pack27.py", "audit_ordinary27_hankel.py", "ordinary27_hankel.py",
        "ordinary27_expand.py", "ordinary27_ci45.py", "verify_ordinary27_trace.py",
        "ordinary27_rhs.py", "make_ordinary27_rhs.py", "check_rhs_moments27.py",
        "ordinary27_trace.cpp", "ordinary27_dual.cpp", "ordinary27_moments.cpp",
        "ordinary27_hankel.cpp", "border_rank.cpp",
    ))
    expected.update({"requirements.txt", "requirements-appendix.txt", "scripts/test_appendix.py",
                     "scripts/release.py", "supplement/cert_hankel27/README.md",
                     "supplement/ORDINARY27_HANKEL.md", "supplement/ORDINARY27_RHS.md"})
    missing = expected - checked
    if missing:
        raise ValueError(f"missing appendix entries in release manifest: {sorted(missing)}")
    check_inputs()
    print("PASS required Hankel and RHS input inventory (9 arrays/archives, 12 reference files)", flush=True)


def check_branch176(checked):
    folder = LEAN / "branch176"
    inventory = check_list(folder, folder / "SHA256SUMS")
    required = {"lean/branch176/" + name for name in inventory | {"SHA256SUMS"}}
    required.update({"scripts/test_branch176.py", "supplement/verify_fixed_t176.py",
                     "supplement/agent_cross/q4/final.coeff",
                     "supplement/agent_cross/q4/slice2_-1.cert"})
    required.update(f"supplement/cert_t176/fix176_{t}.cert" for t in (0, 2, 7, 8, 9, 10, 12))
    required.update("supplement/agent_cross/q4/" + name for name in (
        "relative.txt", "six.txt", "path_1.txt", "present.cpp", "polymat.cpp",
        "checkall.cpp", "verify.py", "check_inputs.py", "terminal.py"))
    if required - checked:
        raise ValueError(f"missing branch files: {sorted(required - checked)}")
    subprocess.run([sys.executable, "-B", str(folder / "inspect_inputs.py"), str(SUP)],
                   cwd=ROOT, check=True)


def integrity():
    checked = check_list(ROOT, ROOT / "SHA256SUMS")
    check_appendix(checked)
    check_branch176(checked)
    for tag, count in (("bound224", 49), ("four", 368), ("probe", 1128)):
        entries = check_list(LEAN, LEAN / "verification" / (tag + ".sha256"))
        if len(entries) != count or any("lean/" + f not in checked for f in entries):
            raise ValueError(f"incomplete Lean snapshot for {tag}")
    print("Source integrity only. No Lean compilation was performed.", flush=True)


def thresholds():
    high = [(a, b) for a in range(1, 33) for b in range(a, 34 - a) if a*b > 165]
    minimal = [(a, b) for a, b in high if not any(
        (x, y) != (a, b) and x <= a and y <= b for x, y in high)]
    assert minimal == [(7, 24), (8, 21), (9, 19), (10, 17), (11, 16), (12, 14), (13, 13)]
    assert all(a+b >= 26 and a*b >= 168 for a, b in high)
    assert 165**4 < 60**5
    print("PASS minimal pairs", minimal, flush=True)


def run(*args):
    print("\n>", " ".join(args), flush=True)
    subprocess.run([sys.executable, "-B", *args], cwd=SUP, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--appendix", action="store_true", help="check the archived Hankel inputs and all 39 RHS systems")
    parser.add_argument("--algebra", action="store_true", help="also run selected python-flint checks")
    parser.add_argument("--skip-integrity", action="store_true", help="for modified working copies only")
    parser.add_argument("--integrity-only", action="store_true", help="check release hashes and stop")
    opt = parser.parse_args()
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        parser.error("run without -O or PYTHONOPTIMIZE")
    if opt.integrity_only and (opt.skip_integrity or opt.algebra or opt.appendix):
        parser.error("--integrity-only must be used alone")
    if not opt.skip_integrity:
        integrity()
    if opt.integrity_only:
        return
    thresholds()
    run("verify156.py")
    run("prime168.py", "scalar168/sfib.log")
    run("scalar168/check_small.py")
    if opt.appendix:
        run("verify_ordinary27_hankel.py")
        run("audit_rhs27.py")
    if opt.algebra:
        run("gate_audit156.py")
        run("audit_frob13_relations.py")
        run("audit_triple27_late.py")
        run("audit_triple169_late.py")
        run("audit_triple169_ramified.py")
        run("replay27.py", "ends")
        run("terminal168.py", "scalar168/final.coeff", "2")
        run("agent_gate/audit_terminal168.py", "scalar168/final.coeff",
            "scalar168/sfib.log", "scalar168/scalar.meta")
    print("\nPASS selected checks. The saved fibre outputs were inputs.")
    print("Large polynomial row checks and the mathematical case analysis are separate.")
    print("This command does not certify the upper bound 165.")


if __name__ == "__main__":
    main()
