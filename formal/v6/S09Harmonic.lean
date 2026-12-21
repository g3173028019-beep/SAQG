import S09Launch

/-! The mixed first-variation table from the same launch gives the
two-gradient matrix in the source normalization. The azimuthal
connection is measured in the same reciprocal frame as the drive. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.S09
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

open Matrix
open SAQG.Quantum.MaterialRankClosure (Reference)
namespace Launch
variable {p : ChartParameters} (b : Launch p)

theorem leading_second (c₁ c₂ η y : ℝ) :
    actualHarmonicLeadingPolynomial c₁ c₂ η y = sourceLeadingMixedHarmonic 2 c₁ c₂ η y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [actualHarmonicLeadingPolynomial,sourceLeadingMixedHarmonic]
  ring

/-- The two reciprocal readouts in the forcing theorem are obtained by
evaluating the same frame used for the mixed rows. -/
theorem reciprocal_drives (r : Reference) (y : ℝ) (E : Fin 3 → Tangent)
    (P : Tangent →ₗ[ℝ] Col3) (hP : ∀ v i, P v i = targetPair p.κ (E i) v)
    (e₁ : P (b.seed r y 0)=![1,0,0]) (e₂ : P (b.seed r y 1)=![0,1,0]) :
    (∀ i, targetPair p.κ (E i) (b.seed r y 0) = if i=0 then 1 else 0) ∧
    (∀ i, targetPair p.κ (E i) (b.seed r y 1) = if i=1 then 1 else 0) := by
  constructor
  · intro i; rw [←hP,e₁]; fin_cases i <;> simp
  · intro i; rw [←hP,e₂]; fin_cases i <;> simp

theorem second_harmonic_gradient
    (α β c₁ c₂ η₁ η₂ y : ℝ) (ha : α≠0) (hb : β≠0)
    (D : MI → MI) (hD : DifferentiableAt ℝ D b.q)
    (h₀ : D b.q = b.d) (hm : ∀ i, fderiv ℝ D b.q (b.s i) = b.dm i)
    (hq : b.q = actualHarmonicRingPoint y)
    (hs : ∀ i, b.s i = actualHarmonicRingDirection i)
    (E : Fin 3 → Tangent) (P : Tangent →ₗ[ℝ] Col3)
    (hP : ∀ v i, P v i = targetPair p.κ (E i) v)
    (E₁ E₂ E₃ : MI → Tangent)
    (hY : actualJointHarmonicLaunch 2 α β E₁ E₂ E₃ =ᶠ[𝓝 b.q] fun x => vel p x (D x))
    (e₁ : DifferentiableMaterialTest E₁ b.q)
    (e₂ : DifferentiableMaterialTest E₂ b.q)
    (e₃ : DifferentiableMaterialTest E₃ b.q)
    (f₁ : P (E₁ b.q) = ![1,0,0]) (f₂ : P (E₂ b.q) = ![0,1,0])
    (f₃ : P (E₃ b.q) = ![0,0,1])
    (g₁ : P (covariant (movingU p) (movingInv p) E₁ (b.s 2) b.q) = ![0,c₁,η₁])
    (g₂ : P (covariant (movingU p) (movingInv p) E₂ (b.s 2) b.q) = ![0,c₂,η₂]) :
    b.mixedJet E =
      actualHarmonicGradientTemplate (sourceLeadingMixedHarmonic 2 c₁ c₂
        (Real.cos (2*y)/2*η₁ + Real.sin (2*y)*η₂) y)
        (actualHarmonicTransverseCorrection 0 0 y (movingU p) (movingInv p) E₁ E₂ P)
        (actualHarmonicTransverseCorrection 1 1 y (movingU p) (movingInv p) E₁ E₂ P)
        α⁻¹ β⁻¹ * actualSourceGradientMatrix α β := by
  have j := b.mixed_derivative D hD h₀ hm _ hY
  rw [hq] at e₁ e₂ e₃ f₁ f₂ f₃
  rw [hq,hs] at g₁ g₂
  have J (i : Fin 3) : covariant (movingU p) (movingInv p)
      (actualJointHarmonicLaunch 2 α β E₁ E₂ E₃) (actualHarmonicRingDirection i)
        (actualHarmonicRingPoint y) = b.M' i := by
    rw [←hq,←hs]; exact j i
  have Eeq := original_actual_harmonic_normalized_native_matrix α β c₁ c₂ η₁ η₂ y
    (movingU p) (movingInv p) E₁ E₂ E₃ P ha hb e₁ e₂ e₃ f₁ f₂ f₃ g₁ g₂
  rw [leading_second] at Eeq
  rw [←Eeq]
  ext i k
  rw [actualSourceGradientMatrix,Matrix.mul_diagonal]
  unfold actualHarmonicReciprocalRows mixedJet
  simp only [Matrix.of_apply,J,hP]
  fin_cases k <;> simp <;> field_simp [ha,hb]

#print axioms second_harmonic_gradient
#print axioms reciprocal_drives
end Launch
end
end SAQG.Sections.Gravity.MaterialGramConnection.S09
