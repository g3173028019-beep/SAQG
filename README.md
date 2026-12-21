<p align="center">
  <img src="assets/cover.svg" width="100%" alt="SAQG — Shared-Area Quantum Gravity. York Quantum Geometry Project.">
</p>

<p align="center">
  <a href="papers/overview/manuscript.pdf"><strong>Read the framework paper</strong></a>　·　
  <a href="docs/REVIEW.md">Check a calculation</a>　·　
  <a href="README.zh-CN.md">中文导读</a>　·　
  <a href="https://github.com/g3173028019-beep/SAQG/releases/tag/v2026.12.21.6.1">Download the papers</a>
</p>

# Shared-Area Quantum Gravity

**Sixth edition · 20 December 2026 · Two revised papers and one companion · 174 pages**

**21 December update** · [Technical paper correction, §17](docs/ERRATUM-17.md) · [Lean 4.37.1 project](formal/v6/) · [Six joint results](formal/v6/checks/JointSix.txt)

The correction restores a missing factor in the intermediate inverse on page 67. Equation (17.3) and the ordering of the responses are unchanged. The formal project records the axiom dependencies of 4,625 named declarations, including prerequisites. The six joint results relate a common calibration to spectral response and a conditional geometric limit.

Can the quantum motion of two ends sharing an area determine the strength of gravity? At a junction the overlap generates a change of shape. An occupied ribbon carries energy between junctions. The proposed dynamics relates its tension to the response of a moving support and to the focusing of light.

| | Manuscript | PDF | Source |
|---|---|---|---|
| **01** | [**Shared-area quantum gravity**](papers/overview/) <br> From the quantum dynamics of a junction to a four-dimensional gravitational field | [16 pages](papers/overview/manuscript.pdf) | [TeX](papers/overview/main.tex) |
| **02** | [**The dynamics of shared area**](papers/theory/) <br> Quantum matter, four-dimensional gravity and the limits of the nonlinear response | [124 pages](papers/theory/manuscript.pdf) | [TeX](papers/theory/main.tex) |
| **03** | [**What radiation can carry away**](papers/return/) <br> Information and recoil · unchanged fifth-edition companion | [34 pages](papers/return/manuscript.pdf) | [TeX](papers/return/main.tex) |

**[Lean checks for §§25–31](formal/v6/checks/SECTIONS-25-31.md)** · [Declarations by section](formal/v6/checks/SectionNames.tsv) · [Merged index](formal/v6/checks/Verified.tsv)

The extension adds 343 source modules. Eight entry points cover pressure, area carriers, the four-core screen, collisions, directional reconstruction and spectral tests. The incremental check covered 1,756 names from the section archives and one local proof for the weld in §27. The paper release above preserves the earlier formal snapshot. Use [the current project](formal/v6/) for the merged sources.

## Follow one physical state

[Start with the quantum evolution](papers/overview/manuscript.pdf#page=2). The paper gives finite-coupling evolution for the shape of two ends at a stationary contact. [The technical paper](papers/theory/manuscript.pdf#page=26) shows how comparing adjacent frames can turn a measured area charge into a four-dimensional curvature term. This requires compatible lengths, a common frame and sufficient independent metric variations.

[Compare the predictions](papers/overview/manuscript.pdf#page=10). Three forces can agree on the static gravitational strength and deposit different energies at the first pair threshold. The proposed reciprocal coupling predicts an intermediate response. On a finite ring, [pressure and wave propagation](papers/theory/manuscript.pdf#page=84) provide further tests of the same calibration.

[Read the nonlinear test](papers/theory/manuscript.pdf#page=113). In the tested nonlinear extension, suppressing real production leaves a growing elastic graviton amplitude. The supported linear response survives. The finite-energy angular-momentum bound depends on dispersion and infrared assumptions. A complete nonlinear ultraviolet theory remains open.

These AI-assisted working papers are open for independent review. [Paper 03](papers/return/) studies recovery when radiation reaches a receiver. General evaporation remains open.

[Review guide](docs/REVIEW.md) · [Build and integrity checks](docs/BUILD.md) · [Lean sources and verification](formal/README.md) · [Edition history](docs/PROVENANCE.md)

The [fifth edition](https://github.com/g3173028019-beep/SAQG/releases/tag/v2026.12.16.5) preserves the previous framework and technical papers. The [clock](papers/clock/) and [scattering](papers/scattering/) studies remain available as historical companions.

[Report a correction](https://github.com/g3173028019-beep/SAQG/issues/new) with the paper, equation and physical assumptions involved.
