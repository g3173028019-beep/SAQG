import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Scalar cutoffs for the fixed-centre Hamiltonian as a function of its
bounded mass resolvent r=(1+M²)⁻¹. The cutoff is an auxiliary functional
calculus regulator, not an extra physical comparison. -/
namespace SAQG.Release.CentreUnitaryCutoff
open Complex
noncomputable section

def centreFrequency (p ε r : ℝ) : ℝ := Real.sqrt (p^2+(max r ε)⁻¹-1)
def cutoffPhase (p ε t r : ℝ) : ℂ := Complex.exp (-(t:ℂ)*(centreFrequency p ε r : ℂ)*I)

theorem cutoffPhase_continuous (p ε t : ℝ) (hε : 0<ε) :
    Continuous (cutoffPhase p ε t) := by
  have hm : Continuous (fun r : ℝ => max r ε) := continuous_id.max continuous_const
  have hi := hm.inv₀ (fun r => (hε.trans_le (le_max_right r ε)).ne')
  exact Complex.continuous_exp.comp ((continuous_const.mul
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      ((continuous_const.add hi).sub continuous_const)))).mul continuous_const)

theorem cutoffPhase_norm (p ε t r : ℝ) : ‖cutoffPhase p ε t r‖=1 := by
  rw [cutoffPhase,Complex.norm_exp]
  simp

theorem cutoffPhase_zero (p ε r : ℝ) : cutoffPhase p ε 0 r=1 := by
  simp [cutoffPhase]

theorem cutoffPhase_add (p ε t u r : ℝ) :
    cutoffPhase p ε (t+u) r=cutoffPhase p ε t r*cutoffPhase p ε u r := by
  simp only [cutoffPhase,Complex.ofReal_add,←Complex.exp_add]
  congr 1
  ring

theorem cutoffPhase_agrees_above_cutoffs (p ε δ t r : ℝ) (hr : max ε δ≤r) :
    cutoffPhase p ε t r=cutoffPhase p δ t r := by
  simp [cutoffPhase,centreFrequency,max_eq_left ((le_max_left _ _).trans hr),
    max_eq_left ((le_max_right _ _).trans hr)]

/-- This uniform weighted estimate implies strongly Cauchy evolution on the
dense range of the positive resolvent once instantiated in continuous CFC. -/
theorem weighted_cutoffPhase_difference (p ε δ t r : ℝ)
    (hε : 0<ε) (hδ : 0<δ) (hr : 0≤r) :
    r*‖cutoffPhase p ε t r-cutoffPhase p δ t r‖ ≤ 2*max ε δ := by
  by_cases h : max ε δ ≤ r
  · rw [cutoffPhase_agrees_above_cutoffs p ε δ t r h,sub_self,norm_zero,mul_zero]
    positivity
  have hD : ‖cutoffPhase p ε t r-cutoffPhase p δ t r‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans_eq (by rw [cutoffPhase_norm,cutoffPhase_norm]; norm_num)
  calc
    r*‖cutoffPhase p ε t r-cutoffPhase p δ t r‖ ≤ r*2 :=
      mul_le_mul_of_nonneg_left hD hr
    _ ≤ 2*max ε δ := by linarith [lt_of_not_ge h]

#print axioms cutoffPhase_continuous
#print axioms cutoffPhase_norm
#print axioms cutoffPhase_add
#print axioms weighted_cutoffPhase_difference
end
end SAQG.Release.CentreUnitaryCutoff
