import Dynamics.RingNullPhaseAttach

/-! The high-harmonic limit is that of the actual measured residue:
a strict finite seam reading cannot match all sufficiently large
travelling harmonics (subject to the model's frequency range). -/
noncomputable section
open Filter Topology SAQG.Quantum
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ring_original_null_eventually_above_finite_read (S : SpectralPort ι)
    (M x a b θ l δ finiteRead : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hl : 0 < l) (hg : ∀ i, δ ≤ S.mass i^2)
    (hstrict : finiteRead < (M/(4*Real.pi))*
      infiniteRingDensity (loadedAxialHeat S x a b δ ha hb hδ hg)) :
    ∀ᶠ h : ℕ in atTop, finiteRead < ringLoadedImageQuotient S M x a b θ l (h:ℤ) 0 :=
  (tendsto_order.1 (ring_original_null_slope_high_harmonic S M x a b θ l δ ha hb hδ hl hg)).1
    _ hstrict

theorem ring_original_null_not_match_strict_finite_read (S : SpectralPort ι)
    (M x a b θ l δ finiteRead : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hl : 0 < l) (hg : ∀ i, δ ≤ S.mass i^2)
    (hstrict : finiteRead < (M/(4*Real.pi))*
      infiniteRingDensity (loadedAxialHeat S x a b δ ha hb hδ hg)) :
    ∃ h : ℕ, 0 < h ∧ finiteRead < ringLoadedImageQuotient S M x a b θ l (h:ℤ) 0 :=
  ((eventually_gt_atTop (0:ℕ)).and
    (ring_original_null_eventually_above_finite_read S M x a b θ l δ finiteRead ha hb hδ hl hg hstrict)).exists

#print axioms ring_original_null_eventually_above_finite_read
#print axioms ring_original_null_not_match_strict_finite_read
end SAQG.Full.Dynamics
