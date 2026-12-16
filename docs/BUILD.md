[SAQG](../README.md) · Reproduction

# Verify and rebuild

The fifth edition is the overview, technical manuscript and information study, in the stable directories `overview`, `theory` and `return`. The earlier clock and scattering papers remain at their original paths for archival use. All five folders are covered by the repository checksum tool.

The 128 pages of the three new papers were rebuilt from standalone sources. The original PDF checks resolved 255 internal destinations and found no blank pages. External references have not been checked exhaustively. The downloadable fifth-edition ZIP contains its own three-paper manifest, build record and verification notes. The repository commands below operate on the full checkout.

## Check the distributed files

From the repository root, using Python 3.9 or later, run

```sh
python tools/papers.py
```

The script checks the ten manuscript files, Lean source and formal guide against [SHA256SUMS](../SHA256SUMS). Use the original bytes of the release or checkout. A checksum identifies a file and says nothing about the soundness of a physical assumption. The checker does not invoke Lean.

## Rebuild one paper

Use a full TeX Live installation with pdfLaTeX, Latin Modern, AMS, mathtools, etoolbox, mathrsfs, bm, geometry, microtype, booktabs, xcolor, fancyhdr, hyperref and bookmark. Choose one command below, or pass `--build all` for the full checkout, including the two archival papers.

```sh
python tools/papers.py --build overview
python tools/papers.py --build theory
python tools/papers.py --build return
python tools/papers.py --build clock
python tools/papers.py --build scattering
```

The script runs three passes with shell escape disabled and writes the results under `build/<paper>/`. It preserves the PDFs under `papers/`. For an intentional source change, use `--skip-check` together with the selected build. The final `main.log` identifies unresolved references or citations. PDF identifiers and timestamps can vary between builds.

## Check the formal statements

Read the [Lean instructions and hypotheses](../formal/README.md) before running [SAQGChecks.lean](../formal/SAQGChecks.lean). Matching a formal conclusion to a physical application also requires checking that the model actually supplies the hypotheses.

[Review questions](REVIEW.md) · [Provenance](PROVENANCE.md)
