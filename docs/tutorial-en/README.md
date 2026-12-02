# Kamae–Weiss tutorial: English edition

The complete English tutorial is available as `kamae-weiss-tutorial-en.pdf` and editable Markdown. It translates the mathematically reviewed Chinese edition without replacing it.

The PDF has 27 pages. All pages were rendered and visually reviewed; 74 display equations, 32 equation tags, and 83 inline identifiers were checked against the Chinese source. This document explains the checked finite-betting proof, distinguishes it from the original measure-theoretic route, and records open nonuniform and source-by-source obligations.

The proof checkpoint is `ae2a38da25ebf297e678ef51d6df1da079688c93`. The Chinese tutorial remains at `../kamae-weiss-tutorial-zh.md` and its existing PDF.

Rendering assets reproduce the authored layout in the documented TeX/Pandoc environment. `build-pdf.sh` expects a working XeLaTeX format and the named DejaVu fonts; its environment paths are the original Linux build paths, not a claim of installation-free portability. See `tutorial-quality-en.json` for artifact hashes and verification.
