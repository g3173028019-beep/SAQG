import Gravity.MaterialActualAngularOrthogonality
import Gravity.MaterialActualHarmonicFiniteGradients

/-! Concrete reciprocal readout from three true target pairings, not
a postulated collection of coordinate functionals. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
open Matrix
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialTwelveRows (Vector SourceRange slipVector phaseVector)
open SAQG.Quantum.MaterialCauchyControl

theorem original_target_pair_smul_right (κ a : ℝ) (X Y : Tangent) :
    targetPair κ X (a • Y)=a*targetPair κ X Y := by
  have C : (a • Y).2=a • Y.2 := rfl
  have L (i : Fin 5) : (a • Y).1 i=a*Y.1 i := rfl
  unfold targetPair laboratoryPair
  rw [C,pair_smul_right]
  simp only [L]
  ring

theorem original_target_pair_smul_left (κ a : ℝ) (X Y : Tangent) :
    targetPair κ (a • X) Y=a*targetPair κ X Y := by
  rw [targetPair_symm κ (a • X),original_target_pair_smul_right,targetPair_symm κ Y]

def originalTargetPairLinear (κ : ℝ) (X : Tangent) : Tangent →ₗ[ℝ] ℝ where
  toFun Y := targetPair κ X Y
  map_add' := targetPair_add_right κ X
  map_smul' a Y := original_target_pair_smul_right κ a X Y

def actualHarmonicReciprocal (κ c : ℝ) (A B H₀ : Tangent) : Tangent →ₗ[ℝ] (Fin 3→ℝ) :=
  LinearMap.pi ![(targetPair κ A A)⁻¹ • originalTargetPairLinear κ A,
    (targetPair κ B B)⁻¹ • originalTargetPairLinear κ B +
      (c/(targetPair κ H₀ H₀)) • originalTargetPairLinear κ H₀,
    (targetPair κ H₀ H₀)⁻¹ • originalTargetPairLinear κ H₀]

theorem original_actual_harmonic_reciprocal_eval
    (κ c : ℝ) (A B H₀ W : Tangent) :
    actualHarmonicReciprocal κ c A B H₀ W =
      ![targetPair κ A W/targetPair κ A A,
        targetPair κ B W/targetPair κ B B+c*targetPair κ H₀ W/targetPair κ H₀ H₀,
        targetPair κ H₀ W/targetPair κ H₀ H₀] := by
  funext i
  fin_cases i <;> simp [actualHarmonicReciprocal,originalTargetPairLinear,div_eq_mul_inv,mul_comm] <;> ring

theorem original_actual_harmonic_reciprocal_basis
    (κ c : ℝ) (A B H₀ : Tangent)
    (n₁ : targetPair κ A A≠0) (n₂ : targetPair κ B B≠0)
    (n₃ : targetPair κ H₀ H₀≠0)
    (n₁₂ : targetPair κ A B=0) (n₁₃ : targetPair κ A H₀=0) (n₂₃ : targetPair κ B H₀=0) :
    let R := actualHarmonicReciprocal κ c A B H₀
    R A=![1,0,0] ∧ R B=![0,1,0] ∧ R (H₀-c • B)=![0,0,1] := by
  intro R
  have n₂₁ : targetPair κ B A=0 := (targetPair_symm κ B A).trans n₁₂
  have n₃₁ : targetPair κ H₀ A=0 := (targetPair_symm κ H₀ A).trans n₁₃
  have n₃₂ : targetPair κ H₀ B=0 := (targetPair_symm κ H₀ B).trans n₂₃
  change actualHarmonicReciprocal κ c A B H₀ A = _ ∧
    actualHarmonicReciprocal κ c A B H₀ B = _ ∧
    actualHarmonicReciprocal κ c A B H₀ (H₀-c • B) = _
  simp only [original_actual_harmonic_reciprocal_eval,n₁₂,n₂₁,n₃₁,n₃₂,
    div_self n₁,div_self n₂,zero_div,mul_zero,add_zero,true_and]
  have arm (X : Tangent) : targetPair κ X (H₀-c • B)=targetPair κ X H₀-c*targetPair κ X B := by
    rw [sub_eq_add_neg,←neg_smul,targetPair_add_right,original_target_pair_smul_right]
    ring
  simp [arm,n₁₂,n₁₃,n₂₃,n₃₂,n₃]
  field_simp
  ring

def originalPhysicalHarmonicReciprocal (p : Reference) : Tangent →ₗ[ℝ] (Fin 3→ℝ) :=
  actualHarmonicReciprocal p.κ (H0Q p)
    (quietNativeToActual p.η p.y p.θ (slipVector p))
    (quietNativeToActual p.η p.y p.θ (phaseVector p))
    (quietNativeToActual p.η p.y p.θ (H0 p))

def actualOriginalHarmonicAngularLast (p : Reference) (W : Vector) : ℝ :=
  quietRingPair p.κ (H0 p) W/quietRingPair p.κ (H0 p) (H0 p)

theorem original_actual_physical_harmonic_reciprocal_angular
    (p : Reference) :
    let R := originalPhysicalHarmonicReciprocal p
    let T := quietNativeToActual p.η p.y p.θ
    let W₁ := originalRingSlipAngularSeedRate p
    let W₂ := originalRingPhaseAngularSeedRate p
    R (T W₁) = ![0,actualHarmonicPhysicalC₁ p,actualOriginalHarmonicAngularLast p W₁] ∧
    R (T W₂) = ![0,actualHarmonicPhysicalC₂ p,actualOriginalHarmonicAngularLast p W₂] := by
  dsimp only
  obtain ⟨g₁,g₂,g₃,g₄⟩ := original_actual_quiet_ring_angular_rate_is_orthogonal_to_slip_phase p
  have h (W : Vector)
      (P : quietRingPair p.κ (slipVector p) W=0)
      (Q : quietRingPair p.κ (phaseVector p) W=0) :
      originalPhysicalHarmonicReciprocal p (quietNativeToActual p.η p.y p.θ W) =
        ![0,originalH0AngularQContribution p W,actualOriginalHarmonicAngularLast p W] := by
    have T := quiet_native_to_actual_isometry p.κ p.η p.y p.θ
    simp only [originalPhysicalHarmonicReciprocal,original_actual_harmonic_reciprocal_eval,T,P,Q,
      zero_div,zero_add,originalH0AngularQContribution,actualOriginalHarmonicAngularLast,quietRingPair]
    rw [target_symm p.κ (H0 p) W]
  exact ⟨h _ g₁ g₂,h _ g₃ g₄⟩

#print axioms original_actual_harmonic_reciprocal_basis
#print axioms original_actual_physical_harmonic_reciprocal_angular
end SAQG.Sections.Gravity.MaterialGramConnection
