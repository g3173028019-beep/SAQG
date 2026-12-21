import Gravity.MaterialActualHarmonicNativeMatrix

/-! Uniform strict second-harmonic mixed rank on the actual compact
prepared ring, conditional only on the stated extension/reciprocal
readout and its regularity, not on a nonzero finite launch determinant. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Matrix
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart

def actualHarmonicPhysicalC₁ (p : Reference) : ℝ :=
  originalH0AngularQContribution p (originalRingSlipAngularSeedRate p)

def actualHarmonicPhysicalC₂ (p : Reference) : ℝ :=
  originalH0AngularQContribution p (originalRingPhaseAngularSeedRate p)

/-- Exact original local-frame launch around the same compact ring.
The remaining geometric inputs are a common regular extension of the
three seed fields, and its same-frame reciprocal identification at the
ring. The finite-gradient rank is a conclusion, not an assumption. -/
theorem original_actual_harmonic_finite_gradients_uniform
    (p : ℝ→Reference) (U Ui : MovingInput→M3)
    (E₁ E₂ E₃ : MovingInput→Tangent)
    (R : ℝ→ Tangent →ₗ[ℝ] (Fin 3 → ℝ)) (η₁ η₂ : ℝ→ℝ) :
    let K := Icc (0:ℝ) (2*Real.pi)
    let L := fun y=>actualHarmonicLeadingPolynomial
      (actualHarmonicPhysicalC₁ (p y)) (actualHarmonicPhysicalC₂ (p y))
      (Real.cos (2*y)/2*η₁ y+Real.sin (2*y)*η₂ y) y
    let X := fun y=>actualHarmonicTransverseCorrection 0 0 y U Ui E₁ E₂ (R y)
    let Z := fun y=>actualHarmonicTransverseCorrection 1 1 y U Ui E₁ E₂ (R y)
    (∀ y∈K,(p y).y=y ∧ 0<(p y).S0 ∧ SourceRange (p y)) →
    ContinuousOn L K → ContinuousOn X K → ContinuousOn Z K →
    (∀ y∈K,
      let q := actualHarmonicRingPoint y
      DifferentiableMaterialTest E₁ q ∧ DifferentiableMaterialTest E₂ q ∧
      DifferentiableMaterialTest E₃ q ∧
      R y (E₁ q) = ![1,0,0] ∧ R y (E₂ q) = ![0,1,0] ∧ R y (E₃ q) = ![0,0,1] ∧
      R y (covariant U Ui E₁ (actualHarmonicRingDirection 2) q) =
        ![0,actualHarmonicPhysicalC₁ (p y),η₁ y] ∧
      R y (covariant U Ui E₂ (actualHarmonicRingDirection 2) q) =
        ![0,actualHarmonicPhysicalC₂ (p y),η₂ y]) →
    ∃ B>0, ∀ α β : ℝ,B<α → B<β → ∀ y∈K,
      (actualHarmonicReciprocalRows α β y U Ui E₁ E₂ E₃ (R y)).det ≠ 0 := by
  intro K L X Z reg lC xC zC reads
  have good (y : ℝ) (hy : y∈K) : (L y).det≠0 := by
    let a := fun y=>Real.cos (2*y)/2*η₁ y+Real.sin (2*y)*η₂ y
    obtain ⟨ey,hs,sp⟩ := reg y hy
    have ⟨g0,g⟩ := original_actual_H0_angular_leading_rank_margin (p y) sp hs 1 (a y) one_ne_zero
    change _ ≤ -(nativeLeadingMatrix 1 (actualHarmonicPhysicalC₁ (p y))
      (actualHarmonicPhysicalC₂ (p y)) (a y) (p y).y).det at g
    rw [ey,actual_harmonic_source_leading_matrix_is_polynomial _ _ _ _ _ one_ne_zero] at g
    change _ ≤ -(L y).det at g
    intro z0
    rw [z0,neg_zero] at g
    exact (not_le_of_gt g0) g
  obtain ⟨B, Bpos, Q⟩ := original_actual_harmonic_gradient_compact_persistence L X Z lC xC zC good
  refine ⟨B,Bpos,?_⟩
  intro α β ha hb y hy
  obtain ⟨e₁,e₂,e₃,r₁,r₂,r₃,w₁,w₂⟩ := reads y hy
  have ev := original_actual_harmonic_normalized_native_matrix α β
    (actualHarmonicPhysicalC₁ (p y)) (actualHarmonicPhysicalC₂ (p y)) (η₁ y) (η₂ y)
    y U Ui E₁ E₂ E₃ (R y) (Bpos.trans ha).ne' (Bpos.trans hb).ne'
    e₁ e₂ e₃ r₁ r₂ r₃ w₁ w₂
  rw [ev]
  exact Q α β ha hb y hy

#print axioms original_actual_harmonic_finite_gradients_uniform
end SAQG.Sections.Gravity.MaterialGramConnection
