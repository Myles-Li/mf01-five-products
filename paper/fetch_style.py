"""Fetch the pinned, unmodified JMLR style from the official repository."""
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen

from build import STYLE_SHA, STYLE_URL, verify_style


def main():
    directory = Path(__file__).resolve().parent
    style = directory / "jmlr2e.sty"
    if style.is_symlink():
        raise SystemExit("Expected a regular style file.")
    if not style.exists():
        with urlopen(STYLE_URL, timeout=60) as response:
            data = response.read(1024 * 1024)
        if sha256(data).hexdigest() != STYLE_SHA:
            raise SystemExit("Unexpected style digest. Nothing was installed.")
        with style.open("xb") as output:
            output.write(data)
    verify_style(directory)
    print(STYLE_URL)
    print(STYLE_SHA, style.name)


if __name__ == "__main__":
    main()
