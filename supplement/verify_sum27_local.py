"""Replay the asymmetric sum-27 deductions at infinity using the tools built in FROB13.md."""
from pathlib import Path
import argparse
import os
import subprocess
import sys

SCRIPTS = (
    "verify_frob13", "verify_frob_lift", "verify_collision182",
    "verify_inner182", "verify_quartic_infty",
    "verify_square27_unit", "verify_quad27",
    "verify_inner27", "audit_inner27",
    "verify_inner27_deep", "audit_inner27_deep",
    "verify_quartic27_zero", "verify_quartic27_split",
    "verify_quartic27_square", "verify_quartic27_common",
    "audit_quartic27_common", "verify_quartic27_curves",
    "verify_tail182", "verify_even27", "verify_even27_zero_b", "verify_even27_zero_c",
    "verify_even_four13", "verify_evenfour27",
    "verify_square_even13", "verify_squareeven27",
    "verify_squareeven27_lift", "audit_squareeven27",
    "verify_ap13", "verify_ap27",
    "verify_triple_infinity13", "verify_triple27_start",
    "verify_triple27_critical", "verify_triple27_cancel", "verify_triple27_high",
    "verify_triple27_last",
)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true",
                        help="reuse the local modular relation files")
    opt = parser.parse_args()
    root = Path(__file__).resolve().parent
    env = dict(os.environ)
    env.update(OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", PYTHONOPTIMIZE="0")
    deps = root / "tmp" / "deps"
    if deps.is_dir():
        env["PYTHONPATH"] = os.pathsep.join(filter(None,(str(deps),env.get("PYTHONPATH"))))
    for name in SCRIPTS:
        cmd = [sys.executable, "-B", name + ".py"]
        if name == "verify_frob13":
            cmd.append("--both")
        if opt.cache and name in ("verify_frob13", "verify_quartic27_split"):
            cmd.append("--cache")
        subprocess.run(cmd, cwd=root, env=env, check=True)
        print("PASS", name,flush=True)
    print(len(SCRIPTS),"checks passed. Relations:", "cached" if opt.cache else "regenerated")

if __name__ == "__main__":
    main()



