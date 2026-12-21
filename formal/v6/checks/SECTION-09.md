# Section 9 · The reference ring and the smooth lift

[Manuscript](../../../papers/theory/main.tex#L2319) · [All sections](SECTIONS.md) · [Source map](Section09Modules.tsv) · [Named checks](Section09Names.tsv) · [Replay entry](Section09.lean)

**Status.** The local differential right inverse and the conditional finite smooth lift have machine-checked proofs. A single reference history meeting all of their physical hypotheses has yet to be exhibited in Lean. The key question is whether the curl used to choose the reference ring remains nonzero for the normal frame used to lift it.

## What the existing proofs give

| Step | Lean source | Scope |
|---|---|---|
| Initial rank and analytic data | [Rank](../SAQGSection09RankAudit.lean) · [Stage inputs](../StageCore.lean) · [Trace](../StageTrace.lean) · [Launch](../FitCircle.lean) | For the specified analytic and matching data, the position and velocity traces pass from the axial to the meridional and time stages. |
| Two independent slides | [Axis](../AxialJoined.lean) · [Physical coordinates](../RingSite.lean) · [Selection](../RegisteredTilt.lean) | The determinant is $-\epsilon\delta/n$. The choice of nonzero tilt requires a regular zero-tilt history for the same controls. |
| Moving charts and the right inverse | [Guard](../GuardPackage.lean) · [Readout](../ResolvedLift.lean) · [Physical lift](../RingLift.lean) | Given the stated reference collar and classical smooth-tame results, including Hamilton III.1.1.3, nearby admissible periodic targets lift on a smaller tube around the ring. The output contains ten metric components and a mark. |
| Reference comparison | [Finite derivative test](../ReferenceCut.lean#L326) · [Control selection](../ReferenceCut.lean#L412) · [Radial calculation](../WitnessReadback.lean) | The comparison theorem accepts finite derivative data. The radial result rules out one fixed continuation. |

## Where the proof stops

The [registered visitor comparison](../JointControl.lean#L206) carries a prescribed frame. The [moving correction](../Gravity/Section09ActualCorrectionLocalJoin.lean) projects a background frame using the tangent Gram matrix of the current immersion. Matching the two at the central circle determines values there. Derivatives in the other physical directions still matter.

Write $H^\nu=\partial_\mu C^{\mu\nu}+\Gamma^\nu_{\alpha\beta}C^{\alpha\beta}$ and $\omega=-C^{-1}H$. The current sufficient test compares $C$ and $H$ and their first derivatives in the four physical directions. In particular $\partial H$ samples second derivatives of $C$. The comparison is sufficient for equality of the curl used by the right inverse. Equality of the two normal fields in an entire neighborhood is unnecessary. Agreement of the induced metric on a neighborhood fixes its Levi-Civita connection, while the contraction also depends on $C$.

For the angular-only continuation of the actual first radial column, the tangency error $r=\langle N,X_x\rangle$ satisfies

$$
r(0)=0,\qquad r'(0)=-\frac{1}{2B_*},\qquad
\lim_{x\to0}\frac{r(x)\Gamma^x_{yy}(x)}{x^2}=-\frac{1}{4B_*}.
$$

This term can enter the relevant derivative order. Its contribution is multiplied by $C^{yy}$, which vanishes in the limiting array. The calculation leaves the net curl difference at finite launch undecided. The manuscript allows a different continuation.

## Proposed repair

Project the frame on the baseline tube first. For each controlled visitor, project using that visitor's immersion. The projector uses first derivatives of the immersion, so the shared third-order immersion data on the physical cut are the natural input for proving equality of the frame derivatives through order two. Evaluate the resulting $C,H$ and their derivatives on that cut, or establish nonzero projected curl directly. The latter would bypass the comparison test.

Identify the registered visitor with the same parameterized temporal history on its physical strip, using matching Cauchy data and analytic uniqueness. Carry the strict baseline estimates, control radii and projected curl through this identification. The intended chain then runs from the physical visit to the nonzero tilt and the guarded-ring lift. This last application remains open.

## Record

The 712-module dependency set adds 528 source files. The 752 public declaration reports include 723 new entries and 29 names already listed. One private helper is visible in the raw report but excluded from that count. These numbers describe the saved module logs, including supporting lemmas. The combined repository was not recompiled for this publication.

Selected original reports cover the [stages](section09/StageTrace.txt), [fit](section09/FitCircle.txt), [control](section09/JointControl.txt), [tilt](section09/RegisteredTilt.txt), [collar](section09/JointTilt.txt), [lift](section09/RingLift.txt), [comparison](section09/ReferenceCut.txt) and [seven witness checks](section09/WitnessReadback.txt).
