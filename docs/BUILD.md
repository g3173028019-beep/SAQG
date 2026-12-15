[SAQG](../README.md)　/　Reproduction

# Verify and rebuild

The repository contains a PDF, a single LaTeX source and a reading guide for each paper. The PDFs may be read directly. No cloud access or local research archive is required to typeset them.

### Check the distributed files

From the repository root, using Python 3.9 or later:

```sh
python tools/papers.py
```

This checks all six PDF and TeX files against [SHA256SUMS](../SHA256SUMS). Use a Git checkout or the corresponding release files with their original bytes.

### Rebuild a paper

Install pdfLaTeX with Latin Modern, AMS, mathtools, mathrsfs, geometry, microtype, booktabs, xcolor, fancyhdr, hyperref and bookmark. A full TeX Live installation includes these packages.

```sh
python tools/papers.py --build overview
python tools/papers.py --build theory
python tools/papers.py --build return
```

Use `--build all` to typeset the collection. The script runs three passes with shell escape disabled and writes to `build/<paper>/`. The PDFs under `papers/` are preserved. Use `--skip-check` for a local source edit.

The release checksums identify the distributed files. A local rebuild may have a different checksum because TeX versions, PDF identifiers and timestamps can differ. If a reference is unresolved, check the final `main.log` in the corresponding output directory.
