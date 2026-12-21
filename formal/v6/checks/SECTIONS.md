# Paper 02 · Lean map for §§2–36

[Technical paper](../../../papers/theory/manuscript.pdf) · [Project guide](../README.md) · [Declaration index](Verified.tsv)

Each of the 35 sections has a source entry below. The section titles link to the manuscript and the right column links to representative Lean files. Scope follows each theorem's hypotheses. Section 9 has a conditional lift and an open reference-state construction.

| § | Manuscript | Lean entry |
|---|---|---|
| 2 | [The physical comparison](../../../papers/theory/main.tex#L263) | [SAQGSection02Audit](../SAQGSection02Audit.lean) |
| 3 | [How a loaded ribbon moves and gravitates](../../../papers/theory/main.tex#L371) | [OriginalSection03](../Foundation/OriginalSection03.lean) |
| 4 | [Locating the end of a ribbon](../../../papers/theory/main.tex#L652) | [OriginalSection04](../Foundation/OriginalSection04.lean) |
| 5 | [A spin junction with a real first-order mass coupling](../../../papers/theory/main.tex#L817) | [Section05JoinedAuditV2](../Quantum/Section05JoinedAuditV2.lean) |
| 6 | [From a massive support to a positive distribution of guide gaps](../../../papers/theory/main.tex#L1292) | [SAQGSection06Audit](../SAQGSection06Audit.lean) |
| 7 | [A shared normal charge calibrated by an occupied guide](../../../papers/theory/main.tex#L1391) | [SAQGSection07Audit](../SAQGSection07Audit.lean) |
| 8 | [A normal-plane law for one dynamical metric](../../../papers/theory/main.tex#L1777) | [Section08ActualNormalizedGlobalVariationsAudit](../Gravity/Section08ActualNormalizedGlobalVariationsAudit.lean) · [Variations](../Atlas8Audit.lean) · [Bracket](../Bracket8Audit.lean) |
| 9 | [How a registered material ring tests ten metric equations](../../../papers/theory/main.tex#L2319) | [ReferenceCut](../ReferenceCut.lean) · [Lift](../RingLift.lean) · **[Open step](SECTION-09.md)** |
| 10 | [How a moving cut carries gravitational momentum](../../../papers/theory/main.tex#L2920) | [Sections10_11](../Sections10_11.lean) |
| 11 | [Quantum weight of a lifted geometry](../../../papers/theory/main.tex#L3215) | [Sections10_11](../Sections10_11.lean) · [Probe](../Gravity/MaterialActualProbeActionConsequences.lean) |
| 12 | [A finite quantum step with one propagating gravitational mode](../../../papers/theory/main.tex#L3392) | [SAQGSection12WardAudit](../SAQGSection12WardAudit.lean) |
| 13 | [Which part of the quantum body moves?](../../../papers/theory/main.tex#L4057) | [SAQGSection13Audit](../SAQGSection13Audit.lean) |
| 14 | [A three-flavor contact and the first nonlinear test](../../../papers/theory/main.tex#L4133) | [Section14EndToEndAudit](../Quantum/Section14EndToEndAudit.lean) |
| 15 | [A positive collective shear and its spacelike response](../../../papers/theory/main.tex#L4274) | [Section15EndToEndAudit](../Dynamics/Section15EndToEndAudit.lean) |
| 16 | [Which gaps does a moving support transmit?](../../../papers/theory/main.tex#L4574) | [Section16EndToEndAudit](../Dynamics/Section16EndToEndAudit.lean) |
| 17 | [Three dynamical responses with identical ground work](../../../papers/theory/main.tex#L4857) | [SAQGSection17Audit](../SAQGSection17Audit.lean) · [Erratum](../../../docs/ERRATUM-17.md) |
| 18 | [A reciprocal contact on the actual first-order body](../../../papers/theory/main.tex#L5031) | [Section18OriginalUnifiedAudit](../Dynamics/Section18OriginalUnifiedAudit.lean) |
| 19 | [Preparing the two load fractions](../../../papers/theory/main.tex#L5699) | [Section19EndToEndAudit](../Dynamics/Section19EndToEndAudit.lean) |
| 20 | [A gravitational inequality at equal low-energy strength](../../../papers/theory/main.tex#L5885) | [SAQGSection20Audit](../SAQGSection20Audit.lean) |
| 21 | [A moving gap can invalidate an apparently exact calibration](../../../papers/theory/main.tex#L5993) | [SAQGSection21Audit](../SAQGSection21Audit.lean) |
| 22 | [One fixed normal charge and a moving quantum load](../../../papers/theory/main.tex#L6155) | [Section22EndToEndAudit](../Dynamics/Section22EndToEndAudit.lean) |
| 23 | [One finite circumference for the guide, the lever and the shear](../../../papers/theory/main.tex#L6368) | [Section23SeamAudit](../Dynamics/Section23SeamAudit.lean) |
| 24 | [The axial stress of a physical ring](../../../papers/theory/main.tex#L6933) | [SAQGSection24Audit](../SAQGSection24Audit.lean) |
| 25 | [Paying for the longitudinal stress of the same guides](../../../papers/theory/main.tex#L7093) | [SAQGSection25](../SAQGSection25.lean) |
| 26 | [Moving area carriers and a local test of gravitational strength](../../../papers/theory/main.tex#L7266) | [Section26OriginalAudit](../Gravity/Section26OriginalAudit.lean) |
| 27 | [A product screen and the curvature of a pulse](../../../papers/theory/main.tex#L7471) | [Section27OriginalJointAudit](../Gravity/Section27OriginalJointAudit.lean) |
| 28 | [What a collision measures about the gravitational clock](../../../papers/theory/main.tex#L7565) | [Section28Audit](../Gravity/Section28Audit.lean) |
| 29 | [Can the same state describe three choices of normal plane?](../../../papers/theory/main.tex#L7858) | [Section29Audit](../Section29Audit.lean) |
| 30 | [One internal shear for the moving support](../../../papers/theory/main.tex#L7958) | [Section30Audit](../Section30Audit.lean) · [UV signs](../Section30UVSignAudit.lean) |
| 31 | [A matter gap predicts which shear channel opens](../../../papers/theory/main.tex#L8234) | [Section31Audit](../Section31Audit.lean) |
| 32 | [What a dynamical metric must add to a supported response](../../../papers/theory/main.tex#L8648) | [Section32And33JointAudit](../Release/Section32And33JointAudit.lean) |
| 33 | [One tidal interaction in matter response and graviton scattering](../../../papers/theory/main.tex#L8823) | [Section33ElasticGrowthJointAudit](../Release/Section33ElasticGrowthJointAudit.lean) |
| 34 | [A finite-energy requirement from crossing](../../../papers/theory/main.tex#L8994) | [OriginalSection34Audit](../Release/OriginalSection34Audit.lean) |
| 35 | [Unitary conversion and the release of separate particles](../../../papers/theory/main.tex#L9161) | [SAQGSection35OriginalAuditV2](../SAQGSection35OriginalAuditV2.lean) |
| 36 | [What the common state explains](../../../papers/theory/main.tex#L9369) | [Section36JointAudit](../SAQG/Section36JointAudit.lean) |

[Sections 2–8, 10–12 and 32–36](DEC22.md) · [Section 9](SECTION-09.md) · [Sections 25–31](SECTIONS-25-31.md)
