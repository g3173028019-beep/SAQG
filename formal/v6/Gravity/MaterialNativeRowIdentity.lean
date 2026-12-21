import Gravity.MaterialGramAcceleration

/-! A native normal first variation is the covariant spatial second-form
row after lowering the true target indices. In particular the spatial
rank argument needs neighborhood normality only along the two affected
spatial derivatives, not a putative nonlinear embedding. -/
open Filter
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {F : H→Laboratory} {U C : H→M3} {q : H}

/-- An actual coordinate variation of the target, with the two mixed metric
component derivatives vanishing, gives exactly the negative source
pairing (including the manuscript's factor of two). -/
theorem normal_first_variation_is_lowered_spatial_row
    (κ : ℝ) (h : AnalyticFieldAt F U C q) (i j n : H)
    (hni : scalarPartial (inducedGram κ F U C n i) j q=0)
    (hnj : scalarPartial (inducedGram κ F U C n j) i q=0) :
    scalarPartial (inducedGram κ F U C i j) n q =
      -2*targetPair κ (targetVelocity F U C n q) (secondForm F U C i j q) := by
  have H := initial_spatial_Gram_rows κ h n i j
  rw [hni,hnj,add_zero,zero_sub] at H
  linarith only [H]

/-- Native normal fields can vary with the material angle. The natural
variation response uses their actual covariant derivatives, and the
identity needs only the two differentiated normality constraints. -/
theorem moving_normal_variation_is_lowered_spatial_row
    (κ : ℝ) (h : AnalyticFieldAt F U C q) (i j : H) {W : H→Tangent}
    (hW : AnalyticTangent W q)
    (hni : scalarPartial (fun r => targetPair κ (W r) (targetVelocity F U C i r)) j q=0)
    (hnj : scalarPartial (fun r => targetPair κ (W r) (targetVelocity F U C j r)) i q=0) :
    targetPair κ (covariant U C W i q) (targetVelocity F U C j q)+
      targetPair κ (targetVelocity F U C i q) (covariant U C W j q) =
      -2*targetPair κ (W q) (secondForm F U C i j q) := by
  rw [target_pair_partial κ (U:=U) (C:=C) hW (targetVelocity_analytic h.lab h.compact h.inverse i) j] at hni
  rw [target_pair_partial κ (U:=U) (C:=C) hW (targetVelocity_analytic h.lab h.compact h.inverse j) i] at hnj
  rw [targetPair_symm κ (targetVelocity F U C i q)]
  change _ = -2*targetPair κ (W q) (covariant U C (targetVelocity F U C j) i q)
  have hsym := raised_connection_torsion_free h.lab h.compact h.inverse h.inverseOn i j
  unfold secondForm at hsym
  rw [← hsym] at hni
  linarith only [hni,hnj]

end
#print axioms moving_normal_variation_is_lowered_spatial_row
#print axioms normal_first_variation_is_lowered_spatial_row
end SAQG.Sections.Gravity.MaterialGramConnection

