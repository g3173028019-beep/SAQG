import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-! Principal branch readback for the filtered moving-shear edge.
The signs 5π/4 and 7π/4 result from +iT in the Fourier factor. -/
noncomputable section
open Filter Set Topology Asymptotics
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace SAQG.Full.Dynamics.Section30.Watson

def modelFrequency (T : ℝ) : ℂ := 1-(T:ℂ)*Complex.I
def normalizedModel (n : ℕ) (z : ℂ) : ℂ :=
  (z-Complex.I)⁻¹ ^ n * ((Real.pi:ℂ)/(z-Complex.I))^(1/2:ℂ)

theorem model_natural_rescale (T : ℝ) (hT : 0<T) (n : ℕ) :
    (modelFrequency T)⁻¹^n*((Real.pi:ℂ)/modelFrequency T)^(1/2:ℂ)
      = ((T^(-(n:ℝ)-1/2):ℝ):ℂ)*normalizedModel n ((T⁻¹:ℝ):ℂ) := by
  have hT' : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
  have hb : modelFrequency T=(T:ℂ)*(((T⁻¹:ℝ):ℂ)-Complex.I) := by
    unfold modelFrequency
    push_cast
    field_simp [hT']
  have hinv : (modelFrequency T)⁻¹ =
      ((T⁻¹:ℝ):ℂ) * (((T⁻¹:ℝ):ℂ)-Complex.I)⁻¹ := by
    rw [hb, mul_inv_rev]
    push_cast
    ring
  rw [div_eq_mul_inv,hinv,div_eq_mul_inv]
  have hq : (Real.pi:ℂ)*(((T⁻¹:ℝ):ℂ)*(((T⁻¹:ℝ):ℂ)-Complex.I)⁻¹)
    = ((T⁻¹:ℝ):ℂ)*((Real.pi:ℂ)*(((T⁻¹:ℝ):ℂ)-Complex.I)⁻¹) := by ring
  rw [hq, Complex.ofReal_mul_cpow (inv_nonneg.2 hT.le), mul_pow]
  simp only [normalizedModel, div_eq_mul_inv, one_mul]
  have hpow : (((T⁻¹:ℝ):ℂ)^(1/2:ℂ)) = ((T^(-1/2:ℝ):ℝ):ℂ) := by
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num]
    rw [← Complex.ofReal_cpow (inv_nonneg.2 hT.le),← Real.rpow_neg_eq_inv_rpow]
    norm_num
  have hn : (((T⁻¹:ℝ):ℂ)^n) = ((T^(-(n:ℝ)):ℝ):ℂ) := by
    rw [Real.rpow_neg hT.le,Real.rpow_natCast]
    simp [inv_pow]
  have ha : ((T^(-(n:ℝ)-1/2):ℝ):ℂ) =
      ((T^(-(n:ℝ)):ℝ):ℂ)*((T^(-1/2:ℝ):ℝ):ℂ) := by
    rw [← Complex.ofReal_mul,← Real.rpow_add hT]
    congr 2
    ring
  rw [show (2:ℂ)⁻¹=1/2 by simp, hpow,hn,show (2:ℝ)⁻¹=1/2 by simp,ha]
  ring

theorem normalized_model_isBigO_sub (n : ℕ) :
    (fun z => normalizedModel n z-normalizedModel n 0) =O[𝓝 (0:ℂ)] (fun z : ℂ => z) := by
  have nz : (0:ℂ)-Complex.I ≠ 0 := by simp
  have hs : (Real.pi:ℂ)/((0:ℂ)-Complex.I) ∈ Complex.slitPlane := by
    rw [show (0:ℂ)-Complex.I = -Complex.I by simp]
    have hI : (-Complex.I)⁻¹=Complex.I := by
      apply inv_eq_of_mul_eq_one_right
      simp [Complex.I_mul_I]
    rw [div_eq_mul_inv,hI,Complex.mem_slitPlane_iff]
    exact Or.inr (by simp [Real.pi_ne_zero])
  have hd : DifferentiableAt ℂ (normalizedModel n) 0 := by
    unfold normalizedModel
    have h : DifferentiableAt ℂ (fun _ : ℂ => (Real.pi:ℂ)) 0 := differentiableAt_const _
    exact (((differentiableAt_id.sub_const Complex.I).inv nz).pow n).mul
      ((h.div (differentiableAt_id.sub_const Complex.I) nz).cpow_const hs)
  simpa using hd.isBigO_sub

theorem normalized_model_value (n : ℕ) :
    normalizedModel n 0 =
      (Real.sqrt Real.pi:ℂ)*Complex.exp (((n:ℂ)*((Real.pi:ℂ)/2)+(Real.pi:ℂ)/4)*Complex.I) := by
  have hI : (-Complex.I)⁻¹=Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    simp [Complex.I_mul_I]
  unfold normalizedModel
  rw [zero_sub,hI,div_eq_mul_inv,hI,Complex.ofReal_mul_cpow Real.pi_pos.le]
  have hp : ((Real.pi:ℂ)^(1/2:ℂ))=(Real.sqrt Real.pi:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  rw [hp,Complex.cpow_def_of_ne_zero Complex.I_ne_zero,Complex.log_I]
  have hi : Complex.I=Complex.exp (((Real.pi:ℂ)/2)*Complex.I) := by
    symm
    rw [Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [show Complex.I^n=(Complex.exp (((Real.pi:ℂ)/2)*Complex.I))^n from congrArg (fun x : ℂ => x^n) hi]
  rw [← Complex.exp_natCast_mul]
  calc
    _ = (Real.sqrt Real.pi:ℂ)*(Complex.exp ((n:ℂ)*((Real.pi:ℂ)/2*Complex.I)) *
      Complex.exp ((Real.pi:ℂ)/2*Complex.I*(1/2:ℂ))) := by ring
    _ = _ := by
      rw [← Complex.exp_add]
      congr 2
      ring

#print axioms model_natural_rescale
#print axioms normalized_model_isBigO_sub
#print axioms normalized_model_value
end SAQG.Full.Dynamics.Section30.Watson
