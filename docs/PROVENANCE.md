[SAQG](../README.md) · Provenance

# Research record

The York Quantum Geometry Project uses **Shared-Area Quantum Gravity (SAQG)** as the working name for this line of research. The project byline identifies the research effort. It makes no claim of institutional affiliation or endorsement.

Human direction set the scientific objectives and publication scope. AI systems performed substantial parts of the construction, derivations, internal cross-checks and writing. The manuscripts were prepared using OpenAI Codex. Earlier editions also acknowledge input from Gemini Neon.

The papers are theoretical working drafts. Their derivations, physical assumptions, literature context and originality remain open to external assessment. The [build checks](BUILD.md) identify the distributed texts. The [Lean development](../formal/README.md) covers selected sixth-edition claims and an earlier companion. The wider physical identifications require independent scrutiny.

## Edition history

### Section 9 · 22 December 2026

[Results and remaining proof](../formal/v6/checks/SECTION-09.md) · [Source inventory](../formal/v6/checks/Section09Modules.tsv) · [Previous revision](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/tree/6b3ede3ffbf5e8b6f8c2a96e8b262662c58c9248/formal/v6)

This merge uses the registered atlas and CK sources from the 02:19 handoff and 03:11 increment, followed by local proofs and the reference-witness calculation. It retains the explicit local matrix instance names of the §9 checkout in the two shared first-jet files. Only these instance names changed in those files. The paper text and the earlier replay records are unchanged. No new combined verification was performed.

### Lean extension for §§2–8, 10–12 and 32–36 · 22 December 2026

[Targeted audit](../formal/v6/checks/DEC22.md) · [Input hashes](../formal/v6/checks/reference.json) · [Previous checkout](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/tree/0533c473b914d4fd0d28c8da97caa0273bb98359/formal/v6)

The update integrates two section archives and the 33 local §8 proof modules. It leaves the existing §9 files and paper texts unchanged. The merged index combines the prior audit and this incremental verification.

### Lean extension for §§25–31 · 21 December 2026

Starting from the [original V6 check set](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/tree/5db9b55e11df54c344969d7519f919190c31d55a/formal/v6), a targeted build added 343 modules and reused 176 unchanged modules from the previous proof set. A missing lemma on the open weld annulus was proved locally in [the signed-square module](../formal/v6/Gravity/Section27PillowSignedSquare.lean#L164). [Verification scope](../formal/v6/checks/SECTIONS-25-31.md) · [Input digests](../formal/v6/checks/reference.json). This update leaves the published papers unchanged.

### [Sixth edition · §17 correction and Lean sources](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/releases/tag/v2026.12.21.6.1) · 21 December 2026

The formalization targets the original sixth-edition manuscript at [45f0de4](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/commit/45f0de419440aa86d08b2ddceabcf7a812ec4e9f). The [erratum](ERRATUM-17.md) explains the corrected intermediate inverse, the unchanged final expression and the corresponding Lean checks. All source modules were rebuilt locally with Lean 4.37.1. [Scope and assumptions](../formal/v6/) · [Rebuild report](../formal/v6/checks/BUILD.md)

### [Sixth edition](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/releases/tag/v2026.12.20.6) · 20 December 2026

The revised framework and technical papers share the same quantum junction, moving support and normalization of the gravitational response. The technical paper follows a proposed nonlinear extension through its failure in graviton scattering. The accompanying information study is unchanged from the fifth edition. These three PDFs total 174 pages. Papers 01 and 02 carry the public working-paper designation. Their scientific text is unchanged from the final revised manuscripts of 20 December.

### [Fifth edition](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/releases/tag/v2026.12.16.5) · 16 December 2026

The framework paper introduces a gravitational matching condition, a local area operator and its energy-weighted response. The technical paper develops the common action, transport, recoil and the conditions for an Einstein limit. The information paper asks how the accessibility of radiation constrains recovery. Together they comprise 128 pages. Read them at the [fifth-edition paper links](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/tree/v2026.12.16.5/papers). The two older companions and the Lean file remain historical material in this checkout. The fourth-edition tag preserves the longer derivations and publication history.

### [Fourth edition](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/releases/tag/v2026.12.15.4) · 15 December 2026

The revised [overview](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/tree/v2026.12.15.4/papers/overview/), [technical paper](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/tree/v2026.12.15.4/papers/theory/) and [black-hole study](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/tree/v2026.12.15.4/papers/return/) ask when a local setting can first affect a receiver. The original clock effect and quantum support obstruction remain comparisons. The finite-contact and continuous-transit proposals change different physical assumptions. A calculation of the apparatus stress tests a separate probe sent after reception.

The [clock](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/tree/v2026.12.15.4/papers/clock/) and [scattering](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/tree/v2026.12.15.4/papers/scattering/) companions retain their third-edition texts. The five papers total 626 pages. The [Lean material](../formal/README.md) is unchanged and supplies no new formal verification of the causality calculations.

[SHA256SUMS](../SHA256SUMS) identifies the files in the current checkout. For older versions use the files at the corresponding release.

### [Third edition](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/releases/tag/v2026.12.15.3) · 15 December 2026

The three main manuscripts are revised together with two new companions on a material clock and on quantum scattering. The five papers total 584 pages. The technical treatment separates different clock laws, fixed-width quantum constructions and limits of spatial resolution. The information studies distinguish storage on a cut, transmission through an open region and recovery from complete outgoing fields.

The finite source in the scattering paper and the register with unbounded occupation in the clock paper require different estimates. The latter also has an explicit receiver calculation at chosen accuracy. Neither result alone establishes how arbitrary collapsing matter forms that register or which gravitational records a physical observer can access.

### [Second edition](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/releases/tag/v2026.12.15.2) · 15 December 2026

The 37-page overview, 285-page technical paper and 110-page information study integrated the preceding analytical updates and common-area research. Five AI collaborators assisted with writing and internal cross-reading. The writing team compared text, bookmarks and rendering across all 432 pages and checked 1,145 internal PDF destinations in that edition.

### [First edition](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/releases/tag/v2026.12.15) · 15 December 2026

The earlier 30-page [Paper 78](https://github.com/g3173028019-beep/ai-automated-quantum-gravity-research/tree/0af433e022bc15724416f824bc0ea5dff4c2a29d/papers/78-shared-area-vacuum), its 211-page technical companion and the 48-page return paper remain available in this edition.

[Review guide](REVIEW.md) · [Papers](../README.md)
