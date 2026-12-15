[SAQG](../README.md) · Reproduction

# Verify and rebuild

Each of the five paper directories contains a PDF, a standalone LaTeX source with its bibliography, and a guide. The LaTeX sources compile independently of one another. The fourth edition revises the overview, theory and black-hole paper. The clock and scattering companions and the Lean development are carried over unchanged. The Lean development has a separate proof environment.

## Check the distributed files

From the repository root, using Python 3.9 or later, run

```sh
python tools/papers.py
```

The script checks the ten manuscript files, Lean source and formal guide against [SHA256SUMS](../SHA256SUMS). Use the original bytes of the release or checkout. A checksum identifies a file and says nothing about the soundness of a physical assumption. The checker does not invoke Lean.

## Rebuild one paper

Use a full TeX Live installation with pdfLaTeX, Latin Modern, AMS, mathtools, etoolbox, mathrsfs, bm, geometry, microtype, booktabs, xcolor, fancyhdr, hyperref and bookmark. Choose one command below, or pass `--build all` for the entire edition.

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
