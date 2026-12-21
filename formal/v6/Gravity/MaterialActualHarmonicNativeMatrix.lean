import Gravity.MaterialActualHarmonicCovariantJet
import Gravity.MaterialActualHarmonicGradientPersistence
import Gravity.MaterialActualAngularLeadingRank

/-! Literal normalized covariant mixed columns for the actual harmonic
launch, expressed in reciprocal coordinates for its three-dimensional
quiet seed plane. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
open Matrix
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialRankClosure
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Sections.Gravity.QuietAnalyticChart

def actualHarmonicRingPoint (y : ℝ) : MovingInput := ((0,0,0,y),0)

def actualHarmonicRingDirection (j : Fin 3) : MovingInput :=
  ![nativeQuietDirection 0 0 1 0,nativeQuietDirection 0 1 0 0,nativeQuietDirection 0 0 0 1] j

def actualHarmonicReciprocalRows
    (α β y : ℝ) (U Ui : MovingInput→M3) (E₁ E₂ E₃ : MovingInput→Tangent)
    (R : Tangent →ₗ[ℝ] (Fin 3 → ℝ)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun i j => (![α⁻¹,β⁻¹,1] : Fin 3 → ℝ) j *
    R (covariant U Ui (actualJointHarmonicLaunch 2 α β E₁ E₂ E₃)
      (actualHarmonicRingDirection j) (actualHarmonicRingPoint y)) i)

def actualHarmonicLeadingPolynomial (c₁ c₂ η y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos (2*y)/2,0,-Real.sin (2*y);
     Real.sin (2*y),0,2*Real.cos (2*y)+c₁*(Real.cos (2*y)/2)+c₂*Real.sin (2*y);
     0,1,η]

def actualHarmonicTransverseCorrection
    (x z : Fin 3) (y : ℝ) (U Ui : MovingInput→M3) (E₁ E₂ : MovingInput→Tangent)
    (R : Tangent →ₗ[ℝ] (Fin 3 → ℝ)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun i j=>if j=z then (Real.cos (2*y)/2) *
      R (covariant U Ui E₁ (actualHarmonicRingDirection x) (actualHarmonicRingPoint y)) i +
      Real.sin (2*y) *
      R (covariant U Ui E₂ (actualHarmonicRingDirection x) (actualHarmonicRingPoint y)) i else 0)

theorem actual_harmonic_source_leading_matrix_is_polynomial
    (α c₁ c₂ η y : ℝ) (ha : α≠0) :
    nativeLeadingMatrix α c₁ c₂ η y = actualHarmonicLeadingPolynomial c₁ c₂ η y := by
  obtain ⟨h₁,h₂,h₃⟩ := actual_launch_derivatives α y
  rw [nativeLeadingMatrix,h₁.deriv,h₂.deriv,h₃.deriv]
  have A : α * Real.cos (2*y) /2 /α = Real.cos (2*y)/2 := by field_simp
  have B : α * Real.sin (2*y) /α = Real.sin (2*y) := by field_simp
  rw [A,B]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [actualHarmonicLeadingPolynomial,launch,launchY]

theorem original_actual_harmonic_normalized_native_matrix
    (α β c₁ c₂ η₁ η₂ y : ℝ) (U Ui : MovingInput→M3)
    (E₁ E₂ E₃ : MovingInput→Tangent)
    (R : Tangent →ₗ[ℝ] (Fin 3 → ℝ))
    (ha : α≠0) (hb : β≠0) :
    let q := actualHarmonicRingPoint y
    DifferentiableMaterialTest E₁ q → DifferentiableMaterialTest E₂ q →
    DifferentiableMaterialTest E₃ q →
    R (E₁ q) = ![1,0,0] → R (E₂ q) = ![0,1,0] → R (E₃ q) = ![0,0,1] →
    R (covariant U Ui E₁ (actualHarmonicRingDirection 2) q) = ![0,c₁,η₁] →
    R (covariant U Ui E₂ (actualHarmonicRingDirection 2) q) = ![0,c₂,η₂] →
    actualHarmonicReciprocalRows α β y U Ui E₁ E₂ E₃ R =
      actualHarmonicGradientTemplate
        (actualHarmonicLeadingPolynomial c₁ c₂ (Real.cos (2*y)/2*η₁+Real.sin (2*y)*η₂) y)
        (actualHarmonicTransverseCorrection 0 0 y U Ui E₁ E₂ R)
        (actualHarmonicTransverseCorrection 1 1 y U Ui E₁ E₂ R) α⁻¹ β⁻¹ := by
  intro q e₁ e₂ e₃ f₁ f₂ f₃ g₁ g₂
  let Y := actualJointHarmonicLaunch 2 α β E₁ E₂ E₃
  let C := Real.cos (2*y)/2
  let S := Real.sin (2*y)
  have xx : covariant U Ui Y (actualHarmonicRingDirection 0) q =
      (((α*C) • E₁ q + C • covariant U Ui E₁ (actualHarmonicRingDirection 0) q) +
      ((α*S) • E₂ q + S • covariant U Ui E₂ (actualHarmonicRingDirection 0) q)) := by
    have T := original_actual_harmonic_launch_covariant_first_jet 2 α β y 0 1 0 U Ui E₁ E₂ E₃ e₁ e₂ e₃
    simpa [Y,q,C,S,actualHarmonicRingDirection,actualHarmonicRingPoint,mul_div_assoc] using T
  have zz : covariant U Ui Y (actualHarmonicRingDirection 1) q =
      C • covariant U Ui E₁ (actualHarmonicRingDirection 1) q +
      S • covariant U Ui E₂ (actualHarmonicRingDirection 1) q + β • E₃ q := by
    have T := original_actual_harmonic_launch_covariant_first_jet 2 α β y 1 0 0 U Ui E₁ E₂ E₃ e₁ e₂ e₃
    simpa [Y,q,C,S,actualHarmonicRingDirection,actualHarmonicRingPoint] using T
  have yy : covariant U Ui Y (actualHarmonicRingDirection 2) q =
      ((-S) • E₁ q + C • covariant U Ui E₁ (actualHarmonicRingDirection 2) q) +
      ((2*Real.cos (2*y)) • E₂ q + S • covariant U Ui E₂ (actualHarmonicRingDirection 2) q) := by
    have T := original_actual_harmonic_launch_covariant_first_jet 2 α β y 0 0 1 U Ui E₁ E₂ E₃ e₁ e₂ e₃
    have e : (- (2 * Real.sin (2*y))) / 2 = -Real.sin (2*y) := by ring
    simpa [Y,q,C,S,actualHarmonicRingDirection,actualHarmonicRingPoint,e] using T
  apply Matrix.ext
  intro i j
  change (![α⁻¹,β⁻¹,1] : Fin 3 → ℝ) j * R (covariant U Ui Y (actualHarmonicRingDirection j) q) i = _
  fin_cases j
  · change α⁻¹ * R (covariant U Ui Y (actualHarmonicRingDirection 0) q) i = _
    rw [xx]
    simp only [actualHarmonicGradientTemplate,Matrix.add_apply,Matrix.smul_apply,
      actualHarmonicTransverseCorrection,Matrix.of_apply,map_add,map_smul,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
    fin_cases i <;> simp [f₁,f₂,actualHarmonicLeadingPolynomial,q,C,S] <;>
      field_simp [ha] <;> ring
  · change β⁻¹ * R (covariant U Ui Y (actualHarmonicRingDirection 1) q) i = _
    rw [zz]
    simp only [actualHarmonicGradientTemplate,Matrix.add_apply,Matrix.smul_apply,
      actualHarmonicTransverseCorrection,Matrix.of_apply,map_add,map_smul,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
    fin_cases i <;> simp [f₃,actualHarmonicLeadingPolynomial,q,C,S] <;>
      field_simp [hb] <;> ring
  · change 1 * R (covariant U Ui Y (actualHarmonicRingDirection 2) q) i = _
    rw [yy]
    simp only [actualHarmonicGradientTemplate,Matrix.add_apply,Matrix.smul_apply,
      actualHarmonicTransverseCorrection,Matrix.of_apply,map_add,map_smul,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
    fin_cases i <;> simp [f₁,f₂,g₁,g₂,actualHarmonicLeadingPolynomial,C,S] <;> ring

#print axioms actual_harmonic_source_leading_matrix_is_polynomial
#print axioms original_actual_harmonic_normalized_native_matrix
end SAQG.Sections.Gravity.MaterialGramConnection
