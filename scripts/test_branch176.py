"""Negative controls for the (11,16) witness inventory. No edits to the checkout."""
from hashlib import sha256
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
ADDON = ROOT / "lean" / "branch176"
sys.path.insert(0, str(ADDON))
import inspect_inputs as audit


class BranchInputs(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.stage = Path(scratch.name)
        for line in (ADDON / "SHA256SUMS").read_text("ascii").splitlines():
            name = line.split("  ", 1)[1]
            self.assertTrue((self.stage / name).resolve().is_relative_to(self.stage))
            (self.stage / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ADDON / name, self.stage / name)
        shutil.copyfile(ADDON / "SHA256SUMS", self.stage / "SHA256SUMS")
        self.enterContext(patch.object(audit, "HERE", self.stage))

    def test_missing_point(self):
        (self.stage / "work/n7_34.spr").unlink()
        with self.assertRaises(FileNotFoundError):
            audit.inventories()

    def test_omitted_record(self):
        listing = self.stage / "SHA256SUMS"
        rows = listing.read_bytes().splitlines(keepends=True)
        listing.write_bytes(b"".join(r for r in rows if b"work/n7_34.spr" not in r))
        with self.assertRaisesRegex(ValueError, "inventory mismatch"):
            audit.inventories()

    def test_changed_coefficient_even_after_rehashing(self):
        vec = self.stage / "work/baseRow.vec"
        old = vec.read_bytes()
        new = bytes([(old[0] + 1) % 13]) + old[1:]
        vec.write_bytes(new)
        with self.assertRaisesRegex(ValueError, "digest mismatch"):
            audit.inventories()
        manifest = self.stage / "SHA256SUMS"
        manifest.write_bytes(manifest.read_bytes().replace(
            sha256(old).hexdigest().encode(), sha256(new).hexdigest().encode()))
        audit.inventories()
        with self.assertRaisesRegex(ValueError, "d0"):
            audit.source_checks(ROOT / "supplement")


if __name__ == "__main__":
    unittest.main()
