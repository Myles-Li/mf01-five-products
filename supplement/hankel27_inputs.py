"""Required, portable data for the sum-27 Hankel and RHS appendices."""
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BUNDLE = ROOT / "cert_hankel27"
SCORES = (180, 176, 170)
SUFFIXES = (".txt", ".hankel", ".1.12.piv", ".0.1.piv")


def files(k):
    if k not in (1, 2, 3):
        raise ValueError("case must be 1, 2 or 3")
    yield f"case{SCORES[k - 1]}.npz"
    yield f"infty{k}.npy"
    yield f"rhs{k}.npz"
    for suffix in SUFFIXES:
        yield f"reference/t27_{k}{suffix}"


def required():
    return {name for k in (1, 2, 3) for name in files(k)}


def check_inputs(cases=(1, 2, 3), bundle=BUNDLE):
    """A release manifest generated from an incomplete tree is not enough."""
    digests = {}
    for line in (bundle / "SHA256SUMS").read_text("ascii").splitlines():
        digest, name = line.split("  ", 1)
        if name in digests:
            raise ValueError(f"duplicate appendix input {name}")
        digests[name] = digest
    if set(digests) != required():
        raise ValueError(f"unexpected appendix inventory: {sorted(set(digests) ^ required())}")
    for k in cases:
        for name in files(k):
            f = bundle / name
            if not f.is_file() or f.is_symlink():
                raise ValueError(f"missing or invalid appendix input {name}")
            if sha256(f.read_bytes()).hexdigest() != digests[name]:
                raise ValueError(f"corrupt appendix input {name}")
