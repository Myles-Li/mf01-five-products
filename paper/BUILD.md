# Building the English preprint

[Read the PDF](main.pdf) or start with [main.tex](main.tex). It includes [the reduction](reduction.tex), [the case analysis](cases.tex), [the elimination and references](elimination.tex) and [both appendices](appendix.tex). The typesetting is the JMLR preprint style. It implies no journal submission, acceptance or endorsement.

## Build and inspect

Use Python 3.11 or newer and [Tectonic](https://tectonic-typesetting.github.io/) on your PATH. The release build used Tectonic `0.17.0+20260731` on Windows x64. From the repository root, in a clean working copy, run

```sh
python -B paper/fetch_style.py
python -B paper/build.py --output rebuilt.pdf
python -m pip install -r paper/requirements.txt
python -B paper/check_pdf.py rebuilt.pdf
```

The first command downloads only the official style if missing. A different local file is rejected and left untouched. Tectonic may need network access to populate its own TeX cache on the first run. Once the style and TeX resources are available, use `python -B paper/build.py --cached --output rebuilt.pdf`. Leave out `--output rebuilt.pdf` only to replace the distributed PDF in place. Run the repository integrity check before changing tracked files.

The Python dependencies are needed only for PDF inspection. Expect 13 US Letter pages, embedded fonts, centered page numbers and an empty author field. Inspect the pages visually too. For example, with Poppler installed, run `pdftoppm -png -scale-to 1500 rebuilt.pdf page`. Check the construction on pages 2–3, Lemma 3 on page 4, both tables on pages 5 and 7, the references on page 11 and the two appendices on pages 12–13. The build sets a default source timestamp. Toolchain and font differences can affect PDF bytes. The [manifest](../SHA256SUMS) identifies the distributed PDF.

## Style and permissions

The manuscript uses `\usepackage[preprint]{jmlr2e}`. Obtain [jmlr2e.sty](https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) from [JmlrOrg/jmlr-style-file](https://github.com/JmlrOrg/jmlr-style-file/tree/f413f638b407af76074813f8f88a82a7a5a81e9d). The file is external to the release and retains its upstream notices and terms. For manual installation, save the original bytes in `paper/jmlr2e.sty` with SHA-256 `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3`.

The [helper license](STYLE-LICENSE) covers the AI4Math template code adapted for `build.py` and `check_pdf.py`. It does not license the JMLR style. The [project terms](../README.md#license) apply to the original manuscript (CC BY 4.0) and original code (MIT). For mathematical checks and the limits of the Lean coverage see [REPRODUCE.md](../REPRODUCE.md).
