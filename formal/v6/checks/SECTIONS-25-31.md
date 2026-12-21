# Sections 25–31 · Incremental Lean audit

[Project guide](../README.md) · [Section-to-name index](SectionNames.tsv) · [Module index](SectionModules.tsv) · [Joint audit](Sections25to31.lean) · [Recorded axiom sets](Verified.tsv)

The seven source snapshots refer to the [original sixth-edition text](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/blob/45f0de419440aa86d08b2ddceabcf7a812ec4e9f/papers/theory/main.tex#L7093-L8645). The subsequent correction on line 5003 left these sections unchanged. The extension starts from [5db9b55](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/tree/5db9b55e11df54c344969d7519f919190c31d55a/formal/v6) and uses the same Lean 4.37.1 toolchain and pinned dependency revisions.

## Where to read the proofs

The last column counts distinct names requested by each section's audit entry points. Both §30 entries are counted together. The links to the paper refer to the technical manuscript.

| Section | Scope | Lean entry point | Names |
|---|---|---|---:|
| [25](../../../papers/theory/manuscript.pdf#page=93) | Pressure sharing and the positive kinetic budget at fixed normalization | [Pressure](../SAQGSection25.lean) | 40 |
| [26](../../../papers/theory/manuscript.pdf#page=95) | Moving area carriers, local conservation and a conditional curvature comparison | [Carriers](../Gravity/Section26OriginalAudit.lean) | 73 |
| [27](../../../papers/theory/manuscript.pdf#page=97) | A fixed four-core screen, conserved pulses and the tensor equations before caustics | [Screen](../Gravity/Section27OriginalJointAudit.lean) | 30 |
| [28](../../../papers/theory/manuscript.pdf#page=99) | Pulse overlap, focusing, area and clock bounds at held gap | [Collision](../Gravity/Section28Audit.lean) | 94 |
| [29](../../../papers/theory/manuscript.pdf#page=102) | Directional tests of the kinetic quadratic form, momentum and the warped metric | [Normal planes](../Section29Audit.lean) | 50 |
| [30](../../../papers/theory/manuscript.pdf#page=104) | First opening, measured mass inversion, time tails and sign changes | [Spectrum](../Section30Audit.lean) · [UV signs](../Section30UVSignAudit.lean) | 235 |
| [31](../../../papers/theory/manuscript.pdf#page=107) | Frequency bands, settled loads and reciprocal measurements on one finite system | [Readout](../Section31Audit.lean) | 116 |

The eight entry points reference 638 distinct declarations. The broader log inventory includes supporting results. Of its 1,756 distinct names, 112 already appeared in the original project and 1,644 enter the merged index for the first time. SectionNames.tsv distinguishes direct audit entries from prerequisites. A declaration used by several sections appears once.

## Scope of the result

- The §25 coupling is a proposed pressure assignment. A given apparatus still has to realize it. The §26 comparison uses a regular local congruence and independently counted material.
- The §27 pulse result uses the calibrated leading field equation, the specified four-core geometry and the pre-caustic domain. The §28 clock bound assumes a regular collision before edge signals arrive. The [§29 reconstruction](../Gravity/NormalPlaneTensorReconstruction.lean) uses a common state and equal directional charge data under the specified strain restrictions. These implications alone do not derive a general four-dimensional quantum field equation.
- The introduction to §30 mentions an internal longitudinal delay test without specifying an observable and comparison. That sentence is outside the audit. For the unpulsed two-band ordering in §31 the Lean proof uses a direct finite spectral argument. The separate variance-based derivation in the paper was not checked in full.
- One archived §31 run of the shared LowestLoadedChart module exhausted memory. The identical source passed in the previous project. The present check reuses it and rechecks the relevant named results with the rest of the seven sections.

## Local repair in §27

Three files in the supplied snapshot called `actual_pillow_signed_square_on_whole_weld`, but its definition was absent. The [local proof](../Gravity/Section27PillowSignedSquare.lean#L164) uses the original sheet representative, the parity of the signed corner map, the annulus chart and the identity of the four-cap map on the outer collar. It covers the whole open weld annulus, including the cutoff circle. Each of the three callers compiled without changes. No extra hypothesis or axiom was added.

This lemma is recorded as `Local27` in [Verified.tsv](Verified.tsv) and `local-27` in [SectionNames.tsv](SectionNames.tsv). It is separate from the 638 direct entries and the 1,756 names extracted from earlier logs. [Sources.tsv](Sources.tsv) preserves both input and checked digests. The local addition is the only difference in the 519 incoming source files.

## What ran

Run `python3 verify.py --sections-25-31` from the V6 directory. It selects the eight entries with Lake, checks for all 519 local source outputs and compares the axiom sets reported by Lean for the seven-section inventory. Four private helpers are looked up by their kernel names. The command uses the same allowed axioms as the base project.

The incremental replay reused the 176 byte-identical local dependencies and compiled 343 added sources. All 1,756 names and the local §27 lemma were checked together (1,757 total). An import-only compatibility check loaded the prior and new entry points together. The previous 2,980-name audit is retained as the baseline. This update did not rebuild unrelated modules or rerun the entire merged name list. The combined total of 4,625 counts distinct declarations, including upstream results.
