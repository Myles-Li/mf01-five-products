"""Replay the local characteristic-13 proofs using the tools built in FROB13.md."""
from pathlib import Path
import argparse
import os
import subprocess
import sys

SCRIPTS = (
    "verify_frob13", "verify_frob_lift", "verify_even182",
    "verify_tail182", "verify_collision182", "verify_square_zero182",
    "finite_delta182", "verify_affine182", "verify_inner182",
    "verify_cross_square13", "cross_smooth13", "cross_q13",
    "cross_end13", "cross_collision13",
    "verify_quartic13", "verify_quartic_infty",
    "verify_even_four13",
    "verify_ap13",
    "verify_square_even13",
    "verify_triple13",
    "verify_triple_d13",
    "verify_triple_ap13",
    "verify_triple_center13",
    "verify_triple_shift13",
    "verify_triple_infinity13",
)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true",
                        help="reuse the two local modular relation files")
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
            if opt.cache:
                cmd.append("--cache")
        subprocess.run(cmd, cwd=root, env=env, check=True)
        print("PASS", name,flush=True)
    print(len(SCRIPTS),"checks passed. Relations:", "cached" if opt.cache else "regenerated")

if __name__ == "__main__":
    main()

