# Sections 2–8, 10–12 and 32–36

[Project](../README.md) · [Names by source group](Dec22Names.tsv) · [Modules by source group](Dec22Modules.tsv) · [Lean audit](Dec22.lean) · [Merged declaration index](Verified.tsv)

This update uses [the technical paper](../../../papers/theory/manuscript.pdf). Its section numbers and text in the ranges below agree with the source at [45f0de4](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/blob/45f0de419440aa86d08b2ddceabcf7a812ec4e9f/papers/theory/main.tex). The only manuscript change since that reference was in §17. Section 9 was excluded. See the subsequent [§9 integration](SECTION-09.md).

## Proof map

| Text | Entry points | What to check |
|---|---|---|
| §2 | [Physical setup](../SAQGSection02Audit.lean) | The physical assumptions and the measurements made on one preparation. |
| §§3–4 | [Ribbon](../Foundation/OriginalSection03.lean) · [Ends](../Foundation/OriginalSection04.lean) | Compact currents, rest-frame propagation, endpoint geometry and the contact spectrum in the chosen sectors. |
| §5 | [Joint audit](../Quantum/Section05JoinedAuditV2.lean) | The selected mass, sign and spectral calculations. A general global spectral construction on smooth closed sheets is outside this check. |
| §§6–7 | [Calibration](../SAQGSection06Audit.lean) · [Normal charge](../SAQGSection07Audit.lean) · [Clock](../Quantum/Section07PrimalClock.lean) | The response of a finite body, the occupied guide and the clock calculation. |
| §8 | [Cloud results](../Gravity/Section08ActualNormalizedGlobalVariationsAudit.lean) · [Local comparison](../Atlas8Audit.lean) · [Mixed variations](../Mixed8Final.lean) · [Bracket](../Bracket8Audit.lean) | See the hypotheses below. |
| §§10–11 | [Cut and measure](../Sections10_11.lean) · [Scalar probe](../Gravity/MaterialActualProbeActionConsequences.lean) | Regular fixed-boundary branch. The scalar comparison does not establish the analogous tensor, spin or global periodic claims. |
| §12 | [Reduced evolution](../Causal/Section12MainConclusion.lean) | The specified cut family, physical mode and equal-interval experiment. |
| §§32–33 | [Geometry and source](../Release/Section32And33JointAudit.lean) · [Elastic growth](../Release/Section33ElasticGrowthJointAudit.lean) · [Square bound](../Release/Section33ElasticSquareAudit.lean) | Cancellation and the tested elastic continuation. The three inputs share a common source closure. |
| §34 | [Crossing](../Release/OriginalSection34Audit.lean) | The signed angular moment and the conditional finite-energy requirement. The dispersion hypotheses and the bound on the remainder matter. |
| §35 | [Conversion](../SAQGSection35OriginalAuditV2.lean) · [Green comparison](../Release/Section35MeasuredPreparedGreenAudit.lean) · [Mass integration](../Release/Section35CompactSpacetimeMassObservationAudit.lean) | A prepared centre, fixed-mass Green inputs and the compact-slab tests. Causal release into separately accessible particles needs additional physics. |
| §36 | [Joint conclusions](../SAQG/Section36JointAudit.lean) | Calibration, focusing and a pulse return in the specified reduced experiment. |

### Section 8

The local construction [chooses the Taylor tolerance before shrinking the chart](../Atlas8Obstruction.lean). [S08Final](../S08Final.lean) constructs the geodesic history on sufficiently fine meshes, under the stated registration, shape, regularity and small-neighborhood assumptions. It proves weak convergence and the first two directional variation limits. [Mixed8Final](../Mixed8Final.lean) keeps the stated joint differentiability assumptions. The [compact bracket](../Bracket8.lean) starts with the curvature Euler derivative. These statements do not give a finite-mesh quantum constraint algebra.

### Section 33

[The fixed-order theorem](../Release/Section33ActualElasticEndpoint.lean) uses one released measure for the positive formation term and the elastic partial wave. Formation tends to zero while the real part of the spin-two partial wave grows as the fifth power of squared energy. This identifies an obstruction to the tested extrapolation. It does not decide the all-orders scattering problem.

## Reproduction and scope

Run `python3 verify.py --dec22` from the [project directory](../). The command builds 29 selected targets and checks the names recorded for their dependencies. The [module inventory](Dec22Modules.tsv) lists the paths and digests of incoming sources. The [project source table](Sources.tsv) gives the digests of the versions used for compilation.

The two section archives contribute 2,972 distinct reported names. The local §8 additions contribute 127 named results. The audit checks their union of 3,099 names, including 755 already indexed. Of the 1,266 source paths, 579 are new, including 33 local §8 modules. The [source tail bounds](../Release/CanonicalSourceTails.lean) use the incoming version, which removes an unused inner-product assumption from two estimates. The local §35 proof of square integrability needs that generality. The [half-line norm](../Release/CanonicalHalflineNorm.lean) retains the existing binder spelling. The other 685 shared sources match exactly.

The previous [4,625-name baseline](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/tree/0533c473b914d4fd0d28c8da97caa0273bb98359/formal/v6) and the current incremental audit yield 6,969 distinct names. No full rebuild was performed for this update. The combined index records declarations and supporting lemmas. It is not a count of independent physical results or a certification of entire sections.
