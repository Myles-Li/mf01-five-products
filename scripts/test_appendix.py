"""Regression tests for the v1.0 omission. Run with the appendix dependencies."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

for key in ("MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import verify

sys.path.insert(0, str(ROOT / "supplement"))
from hankel27_inputs import BUNDLE, check_inputs, required


class AppendixTests(unittest.TestCase):
    def setUp(self):
        self.scratch = tempfile.TemporaryDirectory()
        self.addCleanup(self.scratch.cleanup)
        self.cwd = Path(self.scratch.name)
        self.bundle = self.cwd / "cert_hankel27"
        shutil.copytree(BUNDLE, self.bundle)

    def test_manifest_cannot_omit_an_input(self):
        listing = (ROOT / "SHA256SUMS").read_text("ascii").splitlines()
        recorded = {line.split("  ", 1)[1] for line in listing}
        verify.check_appendix(recorded)
        self.assertEqual(len(required()), 21)
        for name in required():
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "missing appendix entries"):
                verify.check_appendix(recorded - {"supplement/cert_hankel27/" + name})
        inner = self.bundle / "SHA256SUMS"
        lines = inner.read_text("ascii").splitlines()
        inner.write_text("\n".join(lines[1:]), encoding="ascii")
        with self.assertRaisesRegex(ValueError, "inventory"):
            check_inputs(bundle=self.bundle)

    def test_missing_and_corrupt(self):
        for name in ("case180.npz", "rhs2.npz", "infty3.npy",
                     "reference/t27_1.txt", "reference/t27_2.hankel",
                     "reference/t27_3.1.12.piv", "reference/t27_1.0.1.piv"):
            with self.subTest(name=name):
                f = self.bundle / name
                original = f.read_bytes()
                f.unlink()
                with self.assertRaisesRegex(ValueError, "missing"):
                    check_inputs(bundle=self.bundle)
                f.write_bytes(original[:-1] + bytes([original[-1] ^ 1]))
                with self.assertRaisesRegex(ValueError, "corrupt"):
                    check_inputs(bundle=self.bundle)
                f.write_bytes(original)
        check_inputs(bundle=self.bundle)

    def test_wrong_solution_even_with_new_checksum(self):
        # Change a coefficient of the first solution to a different field element.
        # Updating the test copy's digest deliberately gets past the format gate.
        for name in ("audit_rhs27.py", "verify_ordinary27_hankel.py", "hankel27_inputs.py"):
            shutil.copyfile(ROOT / "supplement" / name, self.cwd / name)
        path = self.bundle / "rhs1.npz"
        old = hashlib.sha256(path.read_bytes()).hexdigest()
        with np.load(path, allow_pickle=False) as data:
            arrays = dict(data)
        row = np.flatnonzero(arrays["x0"][:, 0])[0]
        arrays["x0"][row, 0] = (int(arrays["x0"][row, 0]) + 1) % 13
        np.savez_compressed(path, **arrays)
        new = hashlib.sha256(path.read_bytes()).hexdigest()
        listing = self.bundle / "SHA256SUMS"
        listing.write_text(listing.read_text("ascii").replace(old, new), encoding="ascii")
        check_inputs(bundle=self.bundle)
        proc = subprocess.run([sys.executable, "-B", "audit_rhs27.py", "1"],
                              cwd=self.cwd, capture_output=True, text=True)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("AssertionError: (1, 0,", proc.stderr, proc.stderr)
        self.assertNotIn("identities verified", proc.stdout)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    unittest.main(verbosity=2)
