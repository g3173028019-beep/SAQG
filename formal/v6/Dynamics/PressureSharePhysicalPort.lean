import Dynamics.PressureShareReciprocal
import Dynamics.PressureDirection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The normalized rectangle in share:gain is realized from the actual
finite measured line directions and their positive absorption masses.
No unchanged copy of the phase comparison is placed behind the divider. -/
noncomputable section
namespace SAQG.Full.Dynamics.PressureShare
open Matrix PressureLineMoments
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1150000

variable {I : Type*} [Fintype I]

def finiteMeasuredPressureW (ρ : I→ℝ) (n : I→Fin 3→ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => ∑ p,ρ p*strainRay (n p 0) (n p 1) (n p 2) i*strainRay (n p 0) (n p 1) (n p 2) j

def normalizedPhysicalPressurePort (ρ : I→ℝ) (n : I→Fin 3→ℝ) (F : ℝ) : Matrix I (Fin 5) ℝ :=
  fun p i => Real.sqrt (ρ p/F)*strainRay (n p 0) (n p 1) (n p 2) i

theorem physical_pressure_port_gram (ρ : I→ℝ) (n : I→Fin 3→ℝ) (F : ℝ)
    (hρ : ∀ p,0≤ρ p) (hF : 0<F) :
    let U := normalizedPhysicalPressurePort ρ n F
    Uᴴ*U=F⁻¹ • finiteMeasuredPressureW ρ n := by
  intro U
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,Matrix.smul_apply,
    smul_eq_mul,finiteMeasuredPressureW,U,normalizedPhysicalPressurePort,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have h := Real.sq_sqrt (div_nonneg (hρ p) hF.le)
  linear_combination (strainRay (n p 0) (n p 1) (n p 2) i*
    strainRay (n p 0) (n p 1) (n p 2) j)*h

theorem normalized_physical_contraction_iff_budget (ρ : I→ℝ) (n : I→Fin 3→ℝ) (F : ℝ)
    (hρ : ∀ p,0≤ρ p) (hF : 0<F) :
    let U := normalizedPhysicalPressurePort ρ n F
    let W := finiteMeasuredPressureW ρ n
    0≤W ∧ (Uᴴ*U≤1 ↔ W≤F • (1 : Matrix (Fin 5) (Fin 5) ℝ)) := by
  intro U W
  have hU : Uᴴ*U=F⁻¹ • W := physical_pressure_port_gram ρ n F hρ hF
  have hw : W=F • (Uᴴ*U) := by
    rw [hU,smul_smul,mul_inv_cancel₀ hF.ne',one_smul]
  refine ⟨by rw [hw]; exact ((Matrix.posSemidef_conjTranspose_mul_self U).smul hF.le).nonneg,?_⟩
  constructor
  · intro hh
    apply Matrix.le_iff.mpr
    rw [hw,← smul_sub]
    exact ((Matrix.le_iff.mp hh).smul hF.le)
  · intro hh
    have E : (1 : Matrix (Fin 5) (Fin 5) ℝ)-Uᴴ*U =
        F⁻¹ • (F • (1 : Matrix (Fin 5) (Fin 5) ℝ)-W) := by
      rw [hU,smul_sub,smul_smul,inv_mul_cancel₀ hF.ne',one_smul]
    apply Matrix.le_iff.mpr
    rw [E]
    exact (Matrix.le_iff.mp hh).smul (inv_nonneg.mpr hF.le)

theorem actual_measured_pressure_divider (ρ : I→ℝ) (n : I→Fin 3→ℝ) (F : ℝ)
    [DecidableEq I] (hρ : ∀ p,0≤ρ p) (hF : 0<F)
    (hB : finiteMeasuredPressureW ρ n ≤ F • (1 : Matrix (Fin 5) (Fin 5) ℝ)) :
    let U := normalizedPhysicalPressurePort ρ n F
    let W := finiteMeasuredPressureW ρ n
    let G := CFC.sqrt ((1 : Matrix (Fin 5) (Fin 5) ℝ)-F⁻¹ • W)
    (pressureReciprocalBlock U)ᴴ*pressureReciprocalBlock U=1 ∧
    pressureReciprocalBlock U*(pressureReciprocalBlock U)ᴴ=1 ∧
    F • (Uᴴ*U)+F • (Gᴴ*G)=F • (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
  intro U W G
  have hU : Uᴴ*U=F⁻¹ • W := physical_pressure_port_gram ρ n F hρ hF
  have h := (normalized_physical_contraction_iff_budget ρ n F hρ hF).2.mpr hB
  have hG : Gᴴ*G=1-Uᴴ*U := by
    have hR : 0≤(1 : Matrix (Fin 5) (Fin 5) ℝ)-F⁻¹ • W := by rw [← hU]; exact sub_nonneg.mpr h
    unfold G
    rw [(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,CFC.sqrt_mul_sqrt_self _ hR,hU]
  exact ⟨(pressure_reciprocal_block_unitary U h).1,(pressure_reciprocal_block_unitary U h).2,
    by rw [hG,← smul_add]; congr 1; abel⟩

theorem actual_aligned_pressure_W (ρ : ℝ) (n : Fin 3→ℝ) (h : Fin 5→ℝ) :
    let v := strainRay (n 0) (n 1) (n 2)
    (finiteMeasuredPressureW (I:=Unit) (fun _ => ρ) (fun _ => n)) *ᵥ h =
      alignedPressureReadout ρ v h := by
  intro v
  funext i
  change (∑ j : Fin 5, (∑ _ : Unit,ρ*v i*v j)*h j)=
    ρ*(∑ j : Fin 5,v j*h j)*v i
  simp only [Fintype.sum_unique]
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The same two real singular-plane entries, with the fixed harmless
sign choice in the second column. No mixing of outgoing energies. -/
theorem physical_divider_rotation_angle (σ : ℝ) (hσ : 0≤σ) (hσ' : σ≤1) :
    let θ := Real.arccos σ
    !![σ,Real.sqrt (1-σ^2);Real.sqrt (1-σ^2),-σ] =
      !![Real.cos θ,-Real.sin θ;Real.sin θ,Real.cos θ] *
        Matrix.diagonal ![1,-1] := by
  intro θ
  have h₁ : Real.cos θ=σ := Real.cos_arccos (by linarith) hσ'
  have h₂ : Real.sin θ=Real.sqrt (1-σ^2) := Real.sin_arccos σ
  rw [h₁,h₂]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_diagonal]

#print axioms physical_pressure_port_gram
#print axioms normalized_physical_contraction_iff_budget
#print axioms actual_measured_pressure_divider
#print axioms actual_aligned_pressure_W
#print axioms physical_divider_rotation_angle
end SAQG.Full.Dynamics.PressureShare
