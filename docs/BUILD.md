[SAQG](../README.md) · Reproduction

# Verify and rebuild

The sixth edition is the overview, technical manuscript and information study, in the stable directories `overview`, `theory` and `return`. The earlier clock and scattering papers remain at their original paths for archival use. All five folders are covered by the repository checksum tool.

The 21 December update changes one line of the technical source and the corresponding expression on page 67. The corrected PDF retains 124 pages, 166 outline entries and 314 links. The 16-page framework and 34-page information papers are unchanged. The paper ZIP includes the three standalone sources and PDFs. The Lean project is available separately.

## Check the distributed files

From the repository root, using Python 3.9 or later, run

```sh
python tools/papers.py
```

The script checks the ten manuscript files, Lean source and formal guide against [SHA256SUMS](../SHA256SUMS). Use the original bytes of the release or checkout. A checksum identifies a file and says nothing about the soundness of a physical assumption. The checker does not invoke Lean.

## Rebuild one paper

Use a full TeX Live installation with pdfLaTeX, Latin Modern, AMS, mathtools, tabularx, etoolbox, mathrsfs, bm, geometry, microtype, booktabs, xcolor, fancyhdr, hyperref and bookmark. Choose one command below, or pass `--build all` for the full checkout, including the two archival papers.

```sh
python tools/papers.py --build overview
python tools/papers.py --build theory
python tools/papers.py --build return
python tools/papers.py --build clock
python tools/papers.py --build scattering
```

The script runs three passes with shell escape disabled and writes the results under `build/<paper>/`. It preserves the PDFs under `papers/`. For an intentional source change, use `--skip-check` together with the selected build. The final `main.log` identifies unresolved references or citations. PDF identifiers and timestamps can vary between builds.

## Check the formal statements

The [Lean guide](../formal/README.md) covers the full project and earlier companion. In the [V6 directory](../formal/v6/), run `python3 verify.py --hashes` for the local distribution, `python3 verify.py --six` for the joint chain, `python3 verify.py --sections-25-31` for the [eight incremental entry points](../formal/v6/checks/SECTIONS-25-31.md), `python3 verify.py --dec22` for [§§2–8, 10–12 and 32–36](../formal/v6/checks/DEC22.md), `python3 verify.py --section-09` for [§9](../formal/v6/checks/SECTION-09.md) or `python3 verify.py` for the complete check. The project has its own [checksum manifest](../formal/v6/SHA256SUMS).

[Review questions](REVIEW.md) · [Provenance](PROVENANCE.md)
