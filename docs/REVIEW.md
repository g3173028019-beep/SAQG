[SAQG](../README.md) · Review guide

# Questions for a technical reader

Each check below specifies the preparation or mathematical setting. The papers are working drafts. A counterexample that keeps the assumptions intact is particularly helpful.

## 1 · Does the clock measure the same interaction as the graviton?

[01 · Overview](../papers/overview/manuscript.pdf) · [02 · Technical paper](../papers/theory/manuscript.pdf)

Follow an incident pair through a narrow resonance. The proposed cancellation of the unknown lifetime compares a clock excitation and an additional graviton at matched proper frequencies. Keep the incoming and outgoing hard axes aligned in the rest frame, use distinct or orthogonal detectors, and hold the accepted hard channel fixed. Check the branching weights before replacing a selected-channel measurement by a sum over channels. Then ask which step survives a second force or an independently varying acceptance.

In the separate mass and tensor calibration, follow the order of the spatial, homogeneous and short-time limits. The version with an ordinary York clock and a specified material-frame ordering has its own assumptions.

## 2 · Which notion of locality is under test?

[02 · Technical paper](../papers/theory/manuscript.pdf)

For the collision comparison, verify the equality of the initial ordinary stresses and the gravitational data before the pulses meet. Compare the distant clock at the same material event. Check the first surviving contribution from the transverse stress of finite beams. Replacing the finite beams by ideal plane waves can remove it.

For the operator argument, inspect the lower bound on the generator, regularity of its forms, the use of bounded point readings integrated against an ordinary spatial measure, and the deterministic propagation bound in material coordinates. A local quantum field defined only after smearing need not have the assumed point operators. Neither calculation alone constructs a controllable laboratory signalling protocol.

Two additional comparisons are useful. In Appendix N of Paper 02 keep the directional powers of the gravitational waves fixed, change their relative phase, and compare the curvature averaged in proper time with the average per clock tick. In Appendix P use the same three physical meter operations for all five cosine averages. The independent Gaussian error model bounds their combination. The proposed violation exceeds $1/800$ in the short-interval limit for a fixed normal input. A disturbance correlated with the middle error lies outside that model.

## 3 · Does an outgoing record approach its timing bound with exact recoil?

[02 · Technical paper](../papers/theory/manuscript.pdf) · [03 · Black-hole information](../papers/return/manuscript.pdf)

Take $D$ orthogonal messages at rest energy $M$ with the same total energy envelope. Allow a single normalized angular profile conditional on the energy shares, with no extra readable species label. Remove the common time origin in the arrival-time form $T_E$. In units $c=\hbar=1$, the proposed one-profile bound is

$$
\liminf_{D\to\infty}\frac{M\sqrt{\overline{T_E^2}}}{(\log D)^2}
\geq \frac{3}{2\pi^2}.
$$

Reconstruct the symmetric-function count on the energy simplex. Exact three-momentum closure excludes shares larger than one half. Test whether the remaining polygons support enough states with the claimed timing cost. Compare the maximum over a code with the mean over an orthonormal basis. The coefficient 24 also uses the singlet multiplicity and a specific area–mass assignment.

## 4 · What information can escape a stress measurement?

[03 · Black-hole information](../papers/return/manuscript.pdf) · [04 · Common clock](../papers/clock/manuscript.pdf)

On a protected code, every bounded element of the stated stress algebra must compress to a scalar. Check products at different times and the information carried by the support, the charge reference and any discarded field. Equal mean energies alone leave these tests undecided. In the marked two-field model, terminal binding energies can resolve a letter. Keep that different mechanism separate when comparing the measured spectra.

For the trapped experiment, trace the energy that changes the expansion and the charge remaining after the opening. Check whether the early outgoing state is independent of the logical message. If the receiver ignores an inaccessible gravitational memory, what happens to a superposition of two radiation histories?

## 5 · Which spectral assumptions imply full return?

[05 · Scattering theorem](../papers/scattering/manuscript.pdf) · [04 · Application](../papers/clock/manuscript.pdf)

First audit the argument for completeness relative to the point states. In the packet exchange, check convergence of the two directional tails at low frequency and the order of the compactness limits. Next examine how the source on a lower-energy spectral fiber is restricted to the emission shell, and why Fourier inversion separates the time orderings. Check the hypotheses used to rule out excited eigenvectors and the separate sign argument for a unique ground state.

The area register in Paper 04 has unbounded occupation. Verify the added material energy bound, the resolved terminal splittings and the accessibility of every required radiation mode. The timed receiver starts with prepared material, bare input fields in vacuum and access to both quadratures. Its collection bound is an additional claim beyond the inverse at asymptotic times.

## 6 · What was checked formally?

The [Lean guide](../formal/README.md) identifies the formal statements, their hypotheses and the checking environment. Compare each statement with its proposed physical use. The analytical proofs of scattering and the claims about collapse require their own review.

Please [report a correction](https://github.com/g3173028019-beep/SAQG/issues/new) with the edition, paper title, equation or passage, and the specific assumption or step in question. [Build instructions](BUILD.md) and [provenance](PROVENANCE.md) are available separately.
