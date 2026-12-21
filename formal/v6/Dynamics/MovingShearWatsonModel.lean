import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! Damped complex half-integer model for the first §30 edge.
Its half-power and phase use the principal Gaussian branch. -/
noncomputable section
open MeasureTheory Set Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace SAQG.Full.Dynamics.Section30.Watson

def dampedPower (b : ℂ) (p x : ℝ) : ℂ :=
  ((x^p : ℝ):ℂ)*Complex.exp (-b*(x:ℂ))

theorem damped_half_gaussian (b : ℂ) (hb : 0<b.re) :
    (∫ x in Ioi (0:ℝ), dampedPower b (-1/2) x) =
      ((Real.pi:ℂ)/b)^(1/2:ℂ) := by
  rw [← integral_comp_rpow_Ioi_of_pos (g:=dampedPower b (-1/2)) zero_lt_two]
  calc
    _ = ∫ x in Ioi (0:ℝ), 2*Complex.exp (-b*(x:ℂ)^2) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have xp : 0<x := hx
      have h : (x^(2:ℝ))^(-1/2:ℝ)=x⁻¹ := by
        rw [← Real.rpow_mul xp.le,show (2:ℝ)*(-1/2)=-1 by norm_num,Real.rpow_neg_one]
      simp only [dampedPower,show (2:ℝ)-1=1 by norm_num,Real.rpow_one,h,
        Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_ofNat]
      rw [Real.rpow_two,Complex.ofReal_pow]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr xp.ne']
    _ = _ := by
      rw [integral_const_mul,integral_gaussian_complex_Ioi hb]
      ring

theorem damped_power_hasDerivAt (b : ℂ) (p x : ℝ) (hx : 0<x) :
    HasDerivAt (dampedPower b p)
      ((p:ℂ)*dampedPower b (p-1) x-b*dampedPower b p x) x := by
  have hR := Real.hasDerivAt_rpow_const (p:=p) (x:=x) (Or.inl hx.ne')
  have hC := Complex.ofRealCLM.hasDerivAt.scomp x hR
  have he := ((Complex.ofRealCLM.hasDerivAt (x:=x)).const_mul (-b)).cexp
  convert hC.mul he using 1
  · funext y; rfl
  · simp only [dampedPower, Complex.ofRealCLM_apply, Complex.ofReal_one, Function.comp_apply,
      Complex.real_smul, Complex.ofReal_mul, mul_one]
    ring


theorem damped_model_recurrence {b : ℂ} {p : ℝ}
    (hi : IntegrableOn (dampedPower b p) (Ioi 0))
    (hip : IntegrableOn (dampedPower b (p-1)) (Ioi 0))
    (hzero : Tendsto (dampedPower b p) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hTop : Tendsto (dampedPower b p) atTop (𝓝 0)) :
    b*(∫ x in Ioi (0:ℝ), dampedPower b p x)=
      (p:ℂ)*(∫ x in Ioi (0:ℝ), dampedPower b (p-1) x) := by
  have cont : ContinuousWithinAt (Function.update (dampedPower b p) 0 0) (Ici 0) 0 := by
    apply continuousWithinAt_update_same.mpr
    rwa [← Ici_sdiff_left] at hzero
  have tendtop : Tendsto (Function.update (dampedPower b p) 0 0) atTop (𝓝 0) := by
    apply hTop.congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with x hx
    exact (Function.update_of_ne hx 0 (dampedPower b p)).symm
  have hd (x : ℝ) (hx : x∈Ioi (0:ℝ)) :
      HasDerivAt (Function.update (dampedPower b p) 0 0)
        ((p:ℂ)*dampedPower b (p-1) x-b*dampedPower b p x) x := by
    apply (damped_power_hasDerivAt b p x hx).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds (mem_Ioi.mp hx).ne'] with y yh
    exact Function.update_of_ne yh 0 (dampedPower b p)
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto cont hd
    ((hip.const_mul (p:ℂ)).sub (hi.const_mul b)) tendtop
  rw [Function.update_self,sub_zero,integral_sub (hip.const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul] at hh
  exact (sub_eq_zero.mp hh).symm

#print axioms damped_model_recurrence
#print axioms damped_half_gaussian
#print axioms damped_power_hasDerivAt
end SAQG.Full.Dynamics.Section30.Watson
