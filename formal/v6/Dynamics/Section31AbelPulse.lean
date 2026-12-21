import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Original normalized Abel response and exact two-level pulse bracket
in §31 (`three:pulse-value`, `three:pulse-example`). -/
namespace SAQG.Full.Dynamics.Section31
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

def pulseAverage (f : ℝ→ℝ) : ℝ :=
  ∫ u in Ioo (0:ℝ) 1,(2*Real.sqrt (1-u))⁻¹*f u

def twoLevelPulseResponse (u : ℝ) : ℝ :=
  (1-2*(u/4))^2/(1-2*(u/4)+2*(u/4)^2)

private theorem reflected_image :
    (fun v : ℝ => 1-v^2) '' Ioo (0:ℝ) 1=Ioo (0:ℝ) 1 := by
  ext u
  constructor
  · rintro ⟨v,V,rfl⟩
    have V' : v^2<1 := by nlinarith [mul_pos (sub_pos.2 V.2) (show 0<1+v by linarith [V.1])]
    exact ⟨by linarith,by linarith [pow_pos V.1 2]⟩
  · intro U
    have H : 0<1-u := sub_pos.2 U.2
    have J : Real.sqrt (1-u)<1 := by
      have K := Real.sqrt_lt_sqrt H.le (show 1-u<1 by linarith [U.1])
      simpa using K
    refine ⟨Real.sqrt (1-u),⟨Real.sqrt_pos.2 H,J⟩,?_⟩
    change 1-(Real.sqrt (1-u))^2=u
    rw [Real.sq_sqrt H.le]
    ring

private theorem reflected_inj : InjOn (fun v : ℝ=>1-v^2) (Ioo (0:ℝ) 1) := by
  intro a A b B H
  change 1-a^2=1-b^2 at H
  exact (sq_eq_sq₀ A.1.le B.1.le).1 (by linarith)

private theorem reflected_deriv (v : ℝ) :
    HasDerivWithinAt (fun t : ℝ=>1-t^2) (-(2*v)) (Ioo (0:ℝ) 1) v := by
  have D : HasDerivAt (fun t : ℝ=>t^2) (2*v) v := by
    simpa only [show (2:ℕ)-1=1 by norm_num,pow_one,Nat.cast_ofNat] using hasDerivAt_pow 2 v
  exact (D.const_sub 1).hasDerivWithinAt

/-- The normalized Abel weight is removed by the literal reflected-square
Jacobian, including the real square-root endpoint. -/
theorem pulse_average_reflected_square (f : ℝ→ℝ) :
    pulseAverage f=∫ v in Ioo (0:ℝ) 1,f (1-v^2) := by
  have J := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun v _=>reflected_deriv v) reflected_inj (fun u=> (2*Real.sqrt (1-u))⁻¹*f u)
  rw [reflected_image] at J
  unfold pulseAverage
  rw [J]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v V
  have hv : 0<2*v := mul_pos (by norm_num) V.1
  change |-(2*v)| • ((2*Real.sqrt (1-(1-v^2)))⁻¹*f (1-v^2))=f (1-v^2)
  rw [abs_neg,abs_of_pos hv,smul_eq_mul,
    show 1-(1-v^2)=v^2 by ring,Real.sqrt_sq_eq_abs,abs_of_pos V.1,
    ←mul_assoc,mul_inv_cancel₀ hv.ne',one_mul]

private theorem reflected_on_closed : MapsTo (fun v : ℝ=>1-v^2) (Icc (0:ℝ) 1) (Icc 0 1) := by
  intro v V
  exact ⟨by nlinarith [mul_nonneg (sub_nonneg.2 V.2) (show 0≤1+v by linarith [V.1])],
    by linarith [sq_nonneg v]⟩

private theorem reflected_on_open (v : ℝ) (V : v∈Ioo (0:ℝ) 1) : 1-v^2∈Ioo (0:ℝ) 1 := by
  rw [←reflected_image]
  exact ⟨v,V,rfl⟩

private theorem reflected_integrable (f : ℝ→ℝ) (F : ContinuousOn f (Icc (0:ℝ) 1)) :
    IntegrableOn (fun v=>f (1-v^2)) (Ioo (0:ℝ) 1) := by
  have C : Continuous (fun v : ℝ=>1-v^2) := by fun_prop
  exact (F.comp C.continuousOn reflected_on_closed).integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem strict_interval_positive (f : ℝ→ℝ)
    (I : IntegrableOn f (Ioo (0:ℝ) 1)) (H : ∀ t∈Ioo (0:ℝ) 1,0<f t) :
    0<∫ t in Ioo (0:ℝ) 1,f t := by
  have H₀ : 0≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] f := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with t T
    exact (H t T).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae H₀ I).2
  have E : Function.support f ∩ Ioo (0:ℝ) 1=Ioo (0:ℝ) 1 := by
    apply inter_eq_right.2
    intro t T
    exact (H t T).ne'
  rw [E,Real.volume_Ioo]
  norm_num

theorem pulse_average_strict_mono_open (f g : ℝ→ℝ)
    (F : ContinuousOn f (Icc (0:ℝ) 1)) (G : ContinuousOn g (Icc (0:ℝ) 1))
    (H : ∀ u∈Ioo (0:ℝ) 1,f u<g u) : pulseAverage f<pulseAverage g := by
  have HF := reflected_integrable f F
  have HG := reflected_integrable g G
  have HP := strict_interval_positive (fun v=>g (1-v^2)-f (1-v^2)) (HG.sub HF)
    (fun u U=>sub_pos.2 (H _ (reflected_on_open u U)))
  rw [integral_sub HG HF] at HP
  rw [pulse_average_reflected_square f,pulse_average_reflected_square g]
  exact sub_pos.1 HP

theorem pulse_average_affine (a b : ℝ) : pulseAverage (fun u=>a+b*u)=a+(2/3)*b := by
  rw [pulse_average_reflected_square,←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le zero_le_one]
  have D (x : ℝ) : HasDerivAt (fun v=>(a+b)*v-(b/3)*v^3) (a+b*(1-x^2)) x := by
    have H := ((hasDerivAt_id x).const_mul (a+b)).sub (((hasDerivAt_id x).pow 3).const_mul (b/3))
    convert H using 1
    · rfl
    · simp only [id_eq,show (3:ℕ)-1=2 by norm_num,Nat.cast_ofNat,mul_one]
      ring
  have C : Continuous (fun x : ℝ=>a+b*(1-x^2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>D x) (C.intervalIntegrable 0 1)]
  norm_num
  ring

theorem pulse_average_strict_unit_band (f : ℝ→ℝ) (F : ContinuousOn f (Icc (0:ℝ) 1))
    (H : ∀ u∈Ioo (0:ℝ) 1,0<f u ∧ f u<1) :
    0<pulseAverage f ∧ pulseAverage f<1 := by
  have Z : pulseAverage (fun _=>0)=0 := by simpa using pulse_average_affine 0 0
  have O : pulseAverage (fun _=>1)=1 := by simpa using pulse_average_affine 1 0
  exact ⟨Z ▸ pulse_average_strict_mono_open _ _ continuousOn_const F (fun u U=>(H u U).1),
    O ▸ pulse_average_strict_mono_open _ _ F continuousOn_const (fun u U=>(H u U).2)⟩

private theorem two_level_profile_strict_bounds (u : ℝ) (U : u∈Ioo (0:ℝ) 1) :
    1+(-(3/5:ℝ))*u<twoLevelPulseResponse u ∧ twoLevelPulseResponse u<1+(-(1/2:ℝ))*u := by
  let t := u/4
  have h0 : 0<t := by unfold t; linarith [U.1]
  have h1 : t<1/4 := by unfold t; linarith [U.2]
  let d := 1-2*t+2*t^2
  have d0 : 0<d := by unfold d; nlinarith
  have E : u=4*t := by unfold t; ring
  change 1+(-(3/5:ℝ))*u<(1-2*t)^2/d ∧ (1-2*t)^2/d<1+(-(1/2:ℝ))*u
  rw [E,lt_div_iff₀ d0,div_lt_iff₀ d0]
  unfold d
  constructor
  · nlinarith only [mul_pos (mul_pos h0 (show 0<1-3*t by linarith))
      (show 0<1-4*t by linarith)]
  · nlinarith only [mul_pos (sq_pos_of_pos h0) (show 0<1-2*t by linarith)]

theorem equal_two_level_pulse_exact_bracket :
    3/5<pulseAverage twoLevelPulseResponse ∧ pulseAverage twoLevelPulseResponse<2/3 := by
  have C : Continuous twoLevelPulseResponse := by
    have Num : Continuous (fun u : ℝ=>(1-2*(u/4))^2) := by fun_prop
    have Den : Continuous (fun u : ℝ=>1-2*(u/4)+2*(u/4)^2) := by fun_prop
    exact Num.div Den (fun u=>
      (show 0<1-2*(u/4)+2*(u/4)^2 by nlinarith [sq_nonneg (u/4-1/2)]).ne')
  have A := pulse_average_strict_mono_open (fun u=>1+(-(3/5:ℝ))*u) twoLevelPulseResponse
    (by fun_prop) C.continuousOn (fun u U=>(two_level_profile_strict_bounds u U).1)
  have B := pulse_average_strict_mono_open twoLevelPulseResponse (fun u=>1+(-(1/2:ℝ))*u)
    C.continuousOn (by fun_prop) (fun u U=>(two_level_profile_strict_bounds u U).2)
  rw [pulse_average_affine] at A B
  norm_num at A B
  exact ⟨A,B⟩

#print axioms pulse_average_reflected_square
#print axioms pulse_average_strict_mono_open
#print axioms pulse_average_affine
#print axioms pulse_average_strict_unit_band
#print axioms equal_two_level_pulse_exact_bracket
end
end SAQG.Full.Dynamics.Section31
