import Dynamics.OrderExposureSeriesCore
import Dynamics.OrderMidpointCoefficients

/-! The common physical gap controls the original finite-port charts and
the positive CDF harmonized control. The Feynman weight is never replaced
by its mean prior to taking a nonlinear power. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped Nat ENNReal
namespace SAQG.Full.Dynamics

local instance : SFinite ringTime := by unfold ringTime; infer_instance
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

theorem parameterFraction_ae_bounds :
    ∀ᵐ u ∂parameterMeasure, 0 ≤ parameterFraction u ∧ parameterFraction u ≤ 1 := by
  filter_upwards [parameter_ae] with u hu
  unfold parameterFraction
  exact ⟨mul_nonneg hu.1.le (sub_nonneg.2 hu.2.le),
    (mul_le_of_le_one_right hu.1.le (by linarith [hu.1])).trans hu.2.le⟩

def averagedFeynmanPower (n : ℕ) : ℝ :=
  ∫ u, (parameterFraction u)^n ∂parameterMeasure

theorem averagedFeynmanPower_pos (n : ℕ) : 0 < averagedFeynmanPower n := by
  let f := fun u => (parameterFraction u)^n
  have hfm : Measurable f := by unfold f parameterFraction; fun_prop
  have hf : ∀ᵐ u ∂parameterMeasure, 0<f u := by
    filter_upwards [parameter_ae] with u hu
    exact pow_pos (mul_pos hu.1 (sub_pos.2 hu.2)) n
  have hfi : Integrable f parameterMeasure := by
    refine (integrable_const (1:ℝ)).mono' hfm.aestronglyMeasurable ?_
    filter_upwards [parameterFraction_ae_bounds] with u hu
    rw [Real.norm_of_nonneg (pow_nonneg hu.1 _)]
    simpa using pow_le_pow_left₀ hu.1 hu.2 n
  have hs : Function.support f =ᵐ[parameterMeasure] univ :=
    hf.mono (fun _ h => by simp [Function.mem_support,h.ne'])
  change 0 < ∫ u, f u ∂parameterMeasure
  refine (integral_pos_iff_support_of_nonneg_ae (hf.mono (fun _ h => h.le)) hfi).2 ?_
  rw [measure_congr hs,measure_univ]
  exact one_pos

@[simp] theorem averagedFeynmanPower_zero : averagedFeynmanPower 0 = 1 := by
  simp [averagedFeynmanPower]

private theorem gapped_integrand_coeff_norm (s w d z : ℝ) (n : ℕ)
    (hd : 0<d) (hs : d≤s) (hw : 0≤w) (hw' : w≤1) :
    ‖(-z)^n*(w^n*(s^(n+1))⁻¹)‖ ≤ d⁻¹*(|z|/d)^n := by
  have hp : 0<s := hd.trans_le hs
  have hNum : w^n≤1 := by simpa using pow_le_pow_left₀ hw hw' n
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_of_nonneg (by positivity : 0≤w^n*(s^(n+1))⁻¹)]
  calc
    _ ≤ |z|^n*(1*(d^(n+1))⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hNum
        (inv_anti₀ (pow_pos hd _) (pow_le_pow_left₀ hd.le hs _))
        (by positivity) zero_le_one) (pow_nonneg (abs_nonneg _) _)
    _ = _ := by rw [pow_succ d n,div_pow]; field_simp

theorem separated_gapped_resolvent_series {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (s : E → ℝ) (d z : ℝ)
    (hs : Measurable s) (hd : 0<d) (hfloor : ∀ᵐ q ∂μ, d≤s q) (hz : |z|<d) :
    HasSum (fun n : ℕ => (-z)^n*(averagedFeynmanPower n *
      (∫ q, ((s q)^(n+1))⁻¹ ∂μ)))
      (∫ u, ∫ q, (s q+parameterFraction u*z)⁻¹ ∂μ ∂parameterMeasure) := by
  let F := fun p : ℝ×E => (s p.2+parameterFraction p.1*z)⁻¹
  let C := fun n (p : ℝ×E) => (parameterFraction p.1)^n*((s p.2)^(n+1))⁻¹
  let b := fun n : ℕ => d⁻¹*(|z|/d)^n
  have hB : Summable b := (summable_geometric_of_lt_one (div_nonneg (abs_nonneg _) hd.le)
    ((div_lt_one hd).2 hz)).mul_left _
  have hF : Measurable F := by unfold F parameterFraction; fun_prop
  have hC (n : ℕ) : Measurable (C n) := by unfold C parameterFraction; fun_prop
  have hAE : ∀ᵐ p ∂(parameterMeasure.prod μ), (0≤parameterFraction p.1 ∧ parameterFraction p.1≤1) ∧ d≤s p.2 := by
    have hU : Measurable (fun p : ℝ×E => parameterFraction p.1) := by
      unfold parameterFraction; fun_prop
    have hS : MeasurableSet {p : ℝ×E | (0≤parameterFraction p.1 ∧ parameterFraction p.1≤1) ∧ d≤s p.2} :=
      ((measurableSet_le measurable_const hU).inter
        (measurableSet_le hU measurable_const)).inter
        (measurableSet_le measurable_const (hs.comp measurable_snd))
    exact (Measure.ae_prod_iff_ae_ae hS).2
      (parameterFraction_ae_bounds.mono fun _ h => hfloor.mono fun _ h' => ⟨h,h'⟩)
  have hBound (n : ℕ) : ∀ᵐ p ∂(parameterMeasure.prod μ), ‖(-z)^n*C n p‖≤b n :=
    hAE.mono (fun p hp => gapped_integrand_coeff_norm _ _ _ _ _ hd hp.2 hp.1.1 hp.1.2)
  have hGeom : ∀ᵐ p ∂(parameterMeasure.prod μ), HasSum (fun n => (-z)^n*C n p) (F p) := by
    filter_upwards [hAE] with p hp
    let a := s p.2
    let w := parameterFraction p.1
    have ha : 0<a := hd.trans_le hp.2
    have hzw : |z| * w≤|z| := mul_le_of_le_one_right (abs_nonneg _) hp.1.2
    have hh : ‖(-z)*w/a‖<1 := by
      rw [Real.norm_eq_abs,abs_div,abs_mul,abs_neg,abs_of_nonneg hp.1.1,abs_of_pos ha]
      exact (div_lt_one ha).2 (hzw.trans_lt (hz.trans_le hp.2))
    have H := (hasSum_geometric_of_norm_lt_one hh).mul_left a⁻¹
    convert H using 1
    · funext n
      unfold C
      change (-z)^n*(w^n*(a^(n+1))⁻¹) = a⁻¹*((-z)*w/a)^n
      rw [div_pow,mul_pow,pow_succ]
      field_simp
    · unfold F
      change (a+w*z)⁻¹=a⁻¹*(1-(-z)*w/a)⁻¹
      have hp' : a+w*z≠0 := by
        have H' : |z| * w<a := hzw.trans_lt (hz.trans_le hp.2)
        have hL := mul_le_mul_of_nonneg_right (neg_abs_le z) hp.1.1
        exact (show 0<a+w*z by nlinarith).ne'
      have ht : 1-(-z)*w/a≠0 := by
        intro h
        apply hp'
        field_simp [ha.ne'] at h
        linarith
      field_simp [ha.ne',hp',ht]
      ring
  have hH := hasSum_integral_of_dominated_convergence (fun n (_ : ℝ×E) => b n)
    (fun n => ((hC n).const_mul ((-z)^n)).aestronglyMeasurable) hBound
    (Eventually.of_forall (fun _ => hB)) (integrable_const (∑' n, b n)) hGeom
  have hI : Integrable F (parameterMeasure.prod μ) := by
    refine (integrable_const ((d-|z|)⁻¹)).mono' hF.aestronglyMeasurable ?_
    filter_upwards [hAE] with p hp
    have w0 := hp.1.1
    have w1 := hp.1.2
    have hZW := mul_le_mul_of_nonneg_right (neg_abs_le z) w0
    have hW := mul_le_of_le_one_right (abs_nonneg z) w1
    have H : d-|z|≤s p.2+parameterFraction p.1*z := by linarith [hp.2]
    unfold F
    rw [Real.norm_of_nonneg (inv_nonneg.2 ((sub_pos.2 hz).le.trans H))]
    exact inv_anti₀ (sub_pos.2 hz) H
  have hCoeff (n : ℕ) : (∫ p, (-z)^n*C n p ∂(parameterMeasure.prod μ)) =
      (-z)^n*(averagedFeynmanPower n*(∫ q, ((s q)^(n+1))⁻¹ ∂μ)) := by
    rw [integral_const_mul]
    unfold C averagedFeynmanPower
    exact congrArg (fun T : ℝ => (-z)^n*T)
      (integral_prod_mul (μ:=parameterMeasure) (ν:=μ)
        (fun u => parameterFraction u^n) (fun q => ((s q)^(n+1))⁻¹))
  simp_rw [hCoeff,integral_prod _ hI] at hH
  exact hH

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_time_coefficients_uniform (P : SpectralPort ι) (d : ℝ)
    (hd : 0<d) (hg : ∀ i, d≤P.mass i) (n : ℕ) :
    (0≤pairTimeMoment P n/(n)! ∧ pairTimeMoment P n/(n)!≤ (d/2)⁻¹/(d/2)^n) ∧
    (0≤poleTimeMoment P n/(n)! ∧ poleTimeMoment P n/(n)!≤ (d/2)⁻¹/(d/2)^n) := by
  let B := fun t => Real.exp (-d*t)*t^n
  let A := fun t => ((n)!:ℝ)/(d/2)^n*Real.exp (-(d/2)*t)
  have hB : ∀ᵐ t ∂ringTime, B t ≤ A t := by
    filter_upwards [ringTime_ae] with t ht
    have H := measuredPower_le_small_exp n (d/2) t (half_pos hd) ht.le
    unfold B A
    calc
      _ ≤ Real.exp (-d*t)*(((n)!:ℝ)/(d/2)^n*Real.exp (d/2*t)) :=
        mul_le_mul_of_nonneg_left H (Real.exp_nonneg _)
      _ = _ := by
        rw [show Real.exp (-d*t)*(((n)!:ℝ)/(d/2)^n*Real.exp (d/2*t)) =
          ((n)!:ℝ)/(d/2)^n*(Real.exp (-d*t)*Real.exp (d/2*t)) by ring,← Real.exp_add]
        congr 2
        ring
  have hA : Integrable A ringTime := (integrableOn_exp_mul_Ioi (a:= -(d/2))
      (neg_lt_zero.2 (half_pos hd)) 0).const_mul _
  have hAi : (∫ t, A t ∂ringTime) = ((n)!:ℝ)*((d/2)⁻¹/(d/2)^n) := by
    unfold A ringTime
    rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.2 (half_pos hd))]
    simp [div_eq_mul_inv]
    ring
  have hN : 0 < ((n)!:ℝ) := by exact_mod_cast Nat.factorial_pos n
  let F := fun t u => fractionTimePower t n u
  have hF (t : ℝ) (ht : 0<t) : ∀ᵐ u ∂parameterMeasure, 0≤F t u ∧ F t u≤t^n := by
    filter_upwards [parameterFraction_ae_bounds] with u hu
    exact ⟨pow_nonneg (mul_nonneg ht.le hu.1) _,
      pow_le_pow_left₀ (mul_nonneg ht.le hu.1) (mul_le_of_le_one_right ht.le hu.2) _⟩
  have hI (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) : Integrable f parameterMeasure :=
    (hf.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  obtain ⟨hP,hQ⟩ := pairPolePower_integrable P d n hd hg
  have hPair : ∀ᵐ t ∂ringTime,
      0≤(∫ u, pairTimeBias P.p P.mass t u*F t u ∂parameterMeasure) ∧
      (∫ u, pairTimeBias P.p P.mass t u*F t u ∂parameterMeasure)≤B t := by
    filter_upwards [ringTime_ae] with t ht
    have H : ∀ᵐ u ∂parameterMeasure, 0≤pairTimeBias P.p P.mass t u*F t u ∧
        pairTimeBias P.p P.mass t u*F t u≤B t := by
      filter_upwards [parameter_ae,hF t ht] with u hu hf
      have hp := pairTimeBias_mass_bound P d t u ht.le ⟨hu.1.le,hu.2.le⟩ hg
      exact ⟨mul_nonneg hp.1 hf.1,mul_le_mul hp.2 hf.2 hf.1 (Real.exp_nonneg _)⟩
    refine ⟨integral_nonneg_of_ae (H.mono (fun _ h=>h.1)),?_⟩
    have hJ : Continuous (fun u => pairTimeBias P.p P.mass t u*F t u) := by
      unfold F pairTimeBias portTimeHeat fractionTimePower parameterFraction
      fun_prop
    simpa using integral_mono_ae (hI _ hJ.continuousOn) (integrable_const (B t))
      (H.mono (fun _ h=>h.2))
  have hPole : ∀ᵐ t ∂ringTime, 0≤pairTimeMarginal P t*(∫ u, F t u ∂parameterMeasure) ∧
      pairTimeMarginal P t*(∫ u, F t u ∂parameterMeasure)≤B t := by
    filter_upwards [ringTime_ae] with t ht
    have hf := hF t ht
    have hJ : Continuous (F t) := by unfold F fractionTimePower parameterFraction; fun_prop
    have h := integral_mono_ae (hI _ hJ.continuousOn) (integrable_const (t^n)) (hf.mono (fun _ h=>h.2))
    have hU : (∫ u, F t u ∂parameterMeasure)≤t^n := by simpa using h
    have hL := integral_nonneg_of_ae (hf.mono (fun _ h=>h.1))
    have hp := pairTimeMarginal_bounds P d t ht.le hg
    exact ⟨mul_nonneg hp.1 hL,mul_le_mul hp.2 hU hL (Real.exp_nonneg _)⟩
  have hOne (f : ℝ→ℝ) (hf : Integrable f ringTime)
      (h : ∀ᵐ t ∂ringTime, 0≤f t ∧ f t≤B t) :
      0≤(∫ t, f t ∂ringTime)/(n)! ∧ (∫ t, f t ∂ringTime)/(n)!≤ (d/2)⁻¹/(d/2)^n := by
    refine ⟨div_nonneg (integral_nonneg_of_ae (h.mono fun _ h'=>h'.1)) hN.le,(div_le_iff₀ hN).2 ?_⟩
    have H := integral_mono_ae hf hA (h.mp (hB.mono (fun _ h' hh=>hh.2.trans h')))
    rwa [hAi,mul_comm ((n)!:ℝ)] at H
  exact ⟨hOne _ hP hPair,hOne _ hQ hPole⟩

#print axioms separated_gapped_resolvent_series
#print axioms actual_time_coefficients_uniform
end SAQG.Full.Dynamics
