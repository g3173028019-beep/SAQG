import Quantum.MaterialCauchyGeometry

/-! The finite pointwise invertible pivot of the actual compensated
thirteen-coordinate map. No analytic transition is asserted. -/
open Matrix
namespace SAQG.Quantum.MaterialCauchyControl
open SAQG.Quantum.MaterialTwelveRows
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialRankClosure
noncomputable section

attribute [local irreducible] E3 phaseVector targetPair H0Q compensatingB compensatingf
  thirteenReferenceMap integratedReferenceRows

private theorem scalar_pivot (a b c e : ℝ) (he : 0 ≤ e) :
    0 < (1+a^2+b^2)+c^2*e :=
  add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg a)) (sq_nonneg b))
    (mul_nonneg (sq_nonneg c) he)

theorem sealed_actual_thirteenth_pivot_positive (p : Reference) (h : SourceRange p) :
    (0:ℝ) < targetPair p.κ (E3 p) (E3 p) := by
  rw [E3_metric_norm_exact p h]
  exact scalar_pivot (compensatingB p) (compensatingf p) (H0Q p)
    (targetPair p.κ (phaseVector p) (phaseVector p)) (phase_norm_nonnegative p h)

theorem sealed_actual_thirteen_map_invertible (p : Reference) (h : SourceRange p)
    (S : Matrix (Fin 6) (Fin 4) ℝ) (N : Matrix (Fin 2) (Fin 4 ⊕ Fin 6) ℝ)
    (G : Matrix (Fin 1) Twelve ℝ) :
    (thirteenReferenceMap p S N G).det ≠ (0:ℝ) := by
  rw [actual_thirteen_reference_determinant_eq p h S N G]
  have h₁ : (integratedReferenceRows p S N).det ≠ (0:ℝ) :=
    (actual_twelve_reference_rows p h S N).2
  have h₂ : targetPair p.κ (E3 p) (E3 p) ≠ (0:ℝ) :=
    (sealed_actual_thirteenth_pivot_positive p h).ne'
  exact mul_ne_zero h₁ h₂

#print axioms sealed_actual_thirteenth_pivot_positive
#print axioms sealed_actual_thirteen_map_invertible
end
end SAQG.Quantum.MaterialCauchyControl
