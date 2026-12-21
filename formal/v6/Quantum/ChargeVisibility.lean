import Quantum.SharedCharge
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Complex.Trigonometric

/-! Check the open relative phase, Gaussian packet visibility, and the
obstruction to normalized exactly sharp momentum on the noncompact
coordinate. This does not choose a representation for Lorentz holonomy. -/

open MeasureTheory ProbabilityTheory
namespace SAQG.Quantum

noncomputable def chargePhase (P b : ℝ) : ℂ := Complex.exp (((P*b:ℝ):ℂ)*Complex.I)

theorem charge_phase_add (P a b : ℝ) : chargePhase P a*chargePhase P b = chargePhase P (a+b) := by
  rw [chargePhase,chargePhase,chargePhase,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem charge_open_and_closed (P a b : ℝ) :
    chargePhase P a*chargePhase (-P) b = chargePhase P (a-b) ∧
    chargePhase P a*chargePhase (-P) a = 1 := by
  have h : ∀ t, chargePhase (-P) t = chargePhase P (-t) := by
    intro t
    unfold chargePhase
    congr 2
    ring
  constructor
  · rw [h,charge_phase_add,sub_eq_add_neg]
  · rw [h,charge_phase_add,add_neg_cancel,chargePhase]
    simp

theorem charge_gaussian_overlap (μ : ℝ) (variance : NNReal) (b : ℝ) :
    charFun (gaussianReal μ variance) b =
      Complex.exp (Complex.I*(μ:ℂ)*(b:ℂ)-((variance:ℝ):ℂ)*(b:ℂ)^2/2) := by
  rw [charFun_gaussianReal]
  congr 1
  ring

theorem charge_gaussian_visibility (μ : ℝ) (variance : NNReal) (b : ℝ) :
    ‖charFun (gaussianReal μ variance) b‖ = Real.exp (-(variance:ℝ)*b^2/2) := by
  rw [charge_gaussian_overlap,Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, div_eq_mul_inv, pow_two]

/-- Generalized plane waves have nonzero constant amplitude and cannot
represent normalized vectors in the original rapidity Hilbert space. -/
theorem sharp_charge_plane_wave_not_L2 (P : ℝ) (c : ℂ) (hc : c ≠ 0) :
    ¬ MemLp (fun β : ℝ => c*chargePhase P β) 2 volume := by
  intro h
  have hnorm := h.norm
  have he : (fun β : ℝ => ‖c*chargePhase P β‖) = fun _ => ‖c‖ := by
    funext β
    rw [norm_mul,chargePhase,Complex.norm_exp_ofReal_mul_I,mul_one]
  rw [he,memLp_const_iff (by norm_num),Real.volume_univ] at hnorm
  simp [hc] at hnorm

end SAQG.Quantum
