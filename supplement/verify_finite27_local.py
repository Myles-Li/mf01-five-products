"""Small exact checks for the finite charts of the asymmetric sum-27 pairs."""
from pathlib import Path
import os
import sys
import subprocess

SCRIPTS = (
    "verify_square27_unit", "verify_quartic27_square",
    "verify_finite27_square", "verify_finite27_left",
    "verify_finite27_order12", "verify_finite27_order13",
    "verify_finite27_right", "verify_finite27_right10",
    "verify_finite27_regular", "verify_finite27_triple",
    "verify_square_zero182", "verify_finite27_zero", "verify_finite27_isolated",
    "verify_finite27_common", "audit_finite27_common",
    "verify_finite27_even", "audit_finite27_even",
    "verify_collision182", "verify_quartic13", "verify_finite27_last",
)

def main():
    root = Path(__file__).resolve().parent
    env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", PYTHONOPTIMIZE="0")
    deps = root / "tmp" / "deps"
    if deps.is_dir():
        env["PYTHONPATH"] = os.pathsep.join(filter(None,(str(deps),env.get("PYTHONPATH"))))
    for name in SCRIPTS:
        subprocess.run([sys.executable,"-B",name+".py"],cwd=root,env=env,check=True)
        print("PASS",name,flush=True)
    print(len(SCRIPTS),"checks passed.")

if __name__ == "__main__":
    main()
