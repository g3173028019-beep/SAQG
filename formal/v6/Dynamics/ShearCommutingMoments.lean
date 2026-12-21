import Dynamics.ShearCommutingTransfer
import Dynamics.Moments
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! §15.4 exact local coefficients on the literal diagonal rectangular
preparation. The source's guide derivative is evaluated on the same
measured level pushforward as the zeroth and both inverse moments. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 650000

def commutingStaticKernelMoment (μ : Measure ℝ) (n : ℕ) (c : ℝ) : ℝ :=
  ∫ y, ((c+y)⁻¹)^n ∂μ

private theorem commuting_power_reciprocal_deriv (y c : ℝ) (n : ℕ) (h0 : c+y ≠ 0) :
    HasDerivAt (fun x : ℝ => ((x+y)⁻¹)^n)
      (-(n:ℝ)*((c+y)⁻¹)^(n+1)) c := by
  cases n with
  | zero => simpa using hasDerivAt_const c (1:ℝ)
  | succ n =>
    have h := (((hasDerivAt_id c).add_const y).inv h0).pow (n+1)
    convert h using 1
    · funext t
      rfl
    · simp only [id_eq, Nat.add_sub_cancel]
      change -(↑(n+1):ℝ)*((c+y)⁻¹)^(n+1+1) =
        (↑(n+1):ℝ)*((c+y)⁻¹)^n*(-1/(c+y)^2)
      have e : -(1:ℝ)/(c+y)^2 = -((c+y)⁻¹)^2 := by
        rw [inv_pow, div_eq_mul_inv, neg_one_mul]
      rw [show n+1+1=n+2 by omega, pow_add, e]
      ring

theorem commutingStaticKernelMoment_derivative (μ : Measure ℝ) [IsFiniteMeasure μ]
    (n : ℕ) (a c : ℝ) (hy : ∀ᵐ y ∂μ, a≤y) (hc : -a<c) :
    HasDerivAt (commutingStaticKernelMoment μ n) (-(n:ℝ)*commutingStaticKernelMoment μ (n+1) c) c := by
  let r := (a+c)/2
  let U := Metric.ball c r
  have hr : 0<r := by unfold r; linarith
  have hU : U ∈ 𝓝 c := Metric.ball_mem_nhds c hr
  have hl (y : ℝ) (hy0 : a≤y) (t : ℝ) (ht : t∈U) : r≤t+y := by
    have h : |t-c|<r := by simpa [U,Metric.mem_ball,Real.dist_eq] using ht
    have ht' := (abs_lt.mp h).1
    unfold r at *
    linarith
  let F : ℝ→ℝ→ℝ := fun t y => ((t+y)⁻¹)^n
  let D : ℝ→ℝ→ℝ := fun t y => -(n:ℝ)*((t+y)⁻¹)^(n+1)
  have hF (t : ℝ) : Measurable (F t) := by unfold F; fun_prop
  have hD (t : ℝ) : Measurable (D t) := by unfold D; fun_prop
  have hi : Integrable (F c) μ := by
    refine (integrable_const ((r⁻¹)^n : ℝ)).mono' (hF c).aestronglyMeasurable ?_
    filter_upwards [hy] with y hy0
    have H := hl y hy0 c (Metric.mem_ball_self hr)
    have hz : 0<c+y := hr.trans_le H
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0≤F c y by dsimp [F]; positivity)]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hz.le) (inv_anti₀ hr H) n
  have hD_bound : ∀ᵐ y ∂μ, ∀ t ∈ U, ‖D t y‖≤(n:ℝ)*(r⁻¹)^(n+1) := by
    filter_upwards [hy] with y hy0
    intro t ht
    have H := hl y hy0 t ht
    have hz : 0<t+y := hr.trans_le H
    have hn : 0 ≤ (n:ℝ) := by positivity
    dsimp [D]
    rw [abs_mul,abs_neg,abs_of_nonneg hn,
      abs_of_nonneg (show 0≤ ((t+y)⁻¹)^(n+1) by positivity)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr hz.le) (inv_anti₀ hr H) (n+1)) hn
  have hder : ∀ᵐ y ∂μ, ∀ t∈U, HasDerivAt (F · y) (D t y) t := by
    filter_upwards [hy] with y hy0
    exact fun t ht => commuting_power_reciprocal_deriv y t n (hr.trans_le (hl y hy0 t ht)).ne'
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=D)
    (bound:=fun _ => (n:ℝ)*(r⁻¹)^(n+1)) hU
    (.of_forall fun t => (hF t).aestronglyMeasurable) hi
    (hD c).aestronglyMeasurable hD_bound (integrable_const _) hder).2
  unfold D at H
  rw [integral_const_mul] at H
  exact H

variable {ι : Type*} [Fintype ι]

private instance commuteExposureFinite (a b : ℝ) : IsFiniteMeasure (exposureMeasure a b) := by
  unfold exposureMeasure
  infer_instance

private instance commuteParameterFinite : IsFiniteMeasure parameterMeasure := by
  unfold parameterMeasure
  infer_instance

def commutingStaticLevel (m : ι→ℝ) (a b : ℝ) (i : ι) : Measure ℝ :=
  (exposureMeasure a b).map (commutingControlMass m 0 i)

def commutingStaticExposure (m : ι→ℝ) (a b : ℝ) : Measure ℝ :=
  ∑ i, commutingStaticLevel m a b i

omit [Fintype ι] in
private theorem commutingStaticLevel_finite (m : ι→ℝ) (a b : ℝ) (i : ι) :
    IsFiniteMeasure (commutingStaticLevel m a b i) :=
  (exposureMeasure a b).isFiniteMeasure_map _

private instance commutingStaticExposure_finite (m : ι→ℝ) (a b : ℝ) :
    IsFiniteMeasure (commutingStaticExposure m a b) := by
  classical
  refine ⟨?_⟩
  rw [commutingStaticExposure,← Measure.sum_fintype,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  apply ENNReal.sum_lt_top.2
  intro i _
  let _ := commutingStaticLevel_finite m a b i
  exact measure_lt_top _ _

omit [Fintype ι] in
private theorem commutingStaticLevel_gap (m : ι→ℝ) (a b δ : ℝ) (i : ι) (H : δ≤m i) :
    ∀ᵐ s ∂commutingStaticLevel m a b i, δ≤s := by
  have M : Measurable (commutingControlMass m 0 i) := by unfold commutingControlMass; fun_prop
  rw [commutingStaticLevel,ae_map_iff M.aemeasurable (measurableSet_Ici : MeasurableSet (Ici δ))]
  filter_upwards [exposure_support_inner a b] with q Q
  change δ≤commutingControlMass m 0 i q
  unfold commutingControlMass
  linarith [Q.1.1,Q.2.1]

private theorem commutingStaticExposure_gap (m : ι→ℝ) (a b δ : ℝ) (H : ∀ i,δ≤m i) :
    ∀ᵐ s ∂commutingStaticExposure m a b, δ≤s := by
  rw [commutingStaticExposure,ae_finsetSum_measure_iff]
  exact fun i _ => commutingStaticLevel_gap m a b δ i (H i)

def commutingGuideMoment (m : ι→ℝ) (M x a b : ℝ) (n : ℕ) : ℝ :=
  commutingCM M*∑ i,∫ q, ((commutingControlMass m x i q)⁻¹)^n ∂exposureMeasure a b

theorem commuting_guide_first_moment (m : ι→ℝ) (M x a b : ℝ) :
    commutingGuideMoment m M x a b 1=commutingGuideF m M x a b := by
  simp only [commutingGuideMoment,commutingGuideF,pow_one]

private theorem commuting_guide_actual_static_measure (m : ι→ℝ) (M x a b δ : ℝ)
    (H : ∀ i,δ≤m i) (X : -δ<x) (n : ℕ) :
    commutingGuideMoment m M x a b n=commutingCM M*commutingStaticKernelMoment (commutingStaticExposure m a b) n x := by
  unfold commutingGuideMoment commutingStaticKernelMoment commutingStaticExposure
  have I (i : ι) : Integrable (fun s : ℝ => ((x+s)⁻¹)^n) (commutingStaticLevel m a b i) := by
    let _ := commutingStaticLevel_finite m a b i
    refine (integrable_const (((x+δ)⁻¹)^n : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [commutingStaticLevel_gap m a b δ i (H i)] with s Q
    have Y : 0<x+δ := by linarith
    have E : x+δ≤x+s := by linarith
    have Z := Y.trans_le E
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_nonneg.2 Z.le) _)]
    exact pow_le_pow_left₀ (inv_nonneg.2 Z.le) (inv_anti₀ Y E) n
  rw [integral_finsetSum_measure (fun i _ => I i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have A : Measurable (commutingControlMass m 0 i) := by unfold commutingControlMass; fun_prop
  have B : Measurable (fun s : ℝ => ((x+s)⁻¹)^n) := by fun_prop
  rw [commutingStaticLevel,integral_map A.aemeasurable B.aestronglyMeasurable]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => by
    change ((commutingControlMass m x i q)⁻¹)^n=((x+commutingControlMass m 0 i q)⁻¹)^n
    unfold commutingControlMass
    ring

theorem commuting_guide_moment_deriv (m : ι→ℝ) (M x a b δ : ℝ)
    (H : ∀ i,δ≤m i) (X : -δ<x) (n : ℕ) :
    HasDerivAt (fun x => commutingGuideMoment m M x a b n)
      (-(n:ℝ)*commutingGuideMoment m M x a b (n+1)) x := by
  let μ := commutingStaticExposure m a b
  have D := (commutingStaticKernelMoment_derivative μ n δ x
    (commutingStaticExposure_gap m a b δ H) X).const_mul (commutingCM M)
  have A : (fun t => commutingGuideMoment m M t a b n)=ᶠ[𝓝 x]
      fun t => commutingCM M*commutingStaticKernelMoment μ n t := by
    filter_upwards [Ioi_mem_nhds X] with t T
    exact commuting_guide_actual_static_measure m M t a b δ H T n
  have E := D.congr_of_eventuallyEq A
  rw [commuting_guide_actual_static_measure m M x a b δ H X (n+1)]
  exact E.congr_deriv (by change commutingCM M*(-(n:ℝ)*commutingStaticKernelMoment μ (n+1) x)=_; ring)

theorem commuting_measured_first_second_guide_coefficients (m : ι→ℝ) (M x a b δ : ℝ)
    (H : ∀ i,δ≤m i) (X : -δ<x) :
    deriv (fun x => commutingGuideF m M x a b) x= -commutingGuideMoment m M x a b 2 ∧
    deriv (deriv (fun x => commutingGuideF m M x a b)) x=2*commutingGuideMoment m M x a b 3 := by
  have F : (fun x => commutingGuideF m M x a b)=(fun x => commutingGuideMoment m M x a b 1) :=
    funext fun t => (commuting_guide_first_moment m M t a b).symm
  have J (t : ℝ) (T : -δ<t) : deriv (fun x => commutingGuideF m M x a b) t=
      -commutingGuideMoment m M t a b 2 := by
    rw [F,(commuting_guide_moment_deriv m M t a b δ H T 1).deriv]
    norm_num
  have E : deriv (fun x => commutingGuideF m M x a b) =ᶠ[𝓝 x] fun t => -commutingGuideMoment m M t a b 2 := by
    filter_upwards [Ioi_mem_nhds X] with t T
    exact J t T
  refine ⟨J x X,?_⟩
  rw [E.deriv_eq]
  change deriv (-(fun t => commutingGuideMoment m M t a b 2)) x=_
  rw [((commuting_guide_moment_deriv m M x a b δ H X 2).neg).deriv]
  norm_num

theorem commuting_physical_budget (m : ι→ℝ) (M x a b δ : ℝ)
    (hM : 0≤M) (hx : 0≤x) (hd : 0<δ) (hm : ∀ i,δ≤m i) :
    (commutingPhysicalShear m M x a b δ hM hx hd hm).mass=commutingGuideF m M x a b := by
  let P := commutingPhysicalShear m M x a b δ hM hx hd hm
  let _ := P.finite
  have K : P.response 0=P.mass := by
    unfold PositiveShearMeasure.response PositiveShearMeasure.mass
    have E : (fun s : ℝ => s/(s+0))=ᵐ[P.mu] fun _ => (1:ℝ) := by
      filter_upwards [P.gap] with s H
      simp [(P.gap_pos.trans_le H).ne']
    rw [integral_congr_ae E,integral_const,smul_eq_mul,mul_one]
  let _ := parameter_probability
  rw [← K,commuting_physical_transfer m M x a b δ 0 hM hx hd hm le_rfl]
  simp only [mul_zero,add_zero,integral_const]
  rw [measureReal_def,parameter_probability.measure_univ,ENNReal.toReal_one,one_smul]

#print axioms commuting_measured_first_second_guide_coefficients
#print axioms commuting_physical_budget

private theorem commuting_inverse_moment_integrable (P : PositiveShearMeasure) (n : ℕ) :
    Integrable (fun s : ℝ => (s⁻¹)^n) P.mu := by
  let _ := P.finite
  refine (integrable_const ((P.minGap⁻¹)^n)).mono' (by fun_prop) ?_
  filter_upwards [P.gap] with s H
  have sp := P.gap_pos.trans_le H
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_nonneg.2 sp.le) _)]
  exact pow_le_pow_left₀ (inv_nonneg.2 sp.le) (inv_anti₀ P.gap_pos H) n

theorem commuting_physical_inverse_moment (m : ι→ℝ) (M x a b δ : ℝ)
    (hM : 0≤M) (hx : 0≤x) (hd : 0<δ) (hm : ∀ i,δ≤m i) (n : ℕ) :
    (commutingPhysicalShear m M x a b δ hM hx hd hm).inverseMoment n =
      (∫ u, (parameterFraction u)^n ∂parameterMeasure)*commutingGuideMoment m M x a b (n+1) := by
  classical
  let P := commutingPhysicalShear m M x a b δ hM hx hd hm
  let μ (i : ι) := commutingSingleMeasure m M x a b i
  have I (i : ι) : Integrable (fun s : ℝ => (s⁻¹)^n) (μ i) := by
    have Q : μ i≤P.mu :=
      Finset.single_le_sum (f:=μ) (fun _ _ => bot_le) (Finset.mem_univ i)
    exact (commuting_inverse_moment_integrable P n).mono_measure Q
  change (∫ s, (s⁻¹)^n ∂(∑ i, μ i))=_
  rw [integral_finsetSum_measure (fun i _ => I i)]
  unfold commutingGuideMoment
  rw [← mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have R : Measurable (fun s : ℝ => (s⁻¹)^n) := by fun_prop
  have T : Measurable (commutingShelledPole m x i) := by unfold commutingShelledPole commutingControlMass parameterFraction; fun_prop
  have D : Measurable (commutingSampleDensity m M x i) := by unfold commutingSampleDensity commutingControlMass; fun_prop
  unfold μ commutingSingleMeasure
  rw [integral_map T.aemeasurable R.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul D (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have E : (∫ q : CommutingSample, (commutingSampleDensity m M x i q).toReal •
      ((commutingShelledPole m x i q)⁻¹)^n ∂commutingSamples a b) =
    commutingCM M*(∫ q : CommutingSample, ((commutingControlMass m x i q.1)⁻¹)^(n+1)*
      (parameterFraction q.2)^n ∂commutingSamples a b) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [commuting_samples_ae a b] with q H
    let y := commutingControlMass m x i q.1
    let u := parameterFraction q.2
    have Y : 0<y := by unfold y commutingControlMass; linarith [hm i,H.1.1,H.2.1.1]
    have M0 : 0≤commutingCM M := by unfold commutingCM; positivity
    change (ENNReal.ofReal (commutingCM M/y)).toReal • ((y/u)⁻¹)^n =
      commutingCM M*((y⁻¹)^(n+1)*u^n)
    rw [ENNReal.toReal_ofReal (div_nonneg M0 Y.le),smul_eq_mul,inv_div,div_pow,pow_succ,inv_pow]
    ring
  have B := integral_prod_mul (μ:=exposureMeasure a b) (ν:=parameterMeasure)
    (fun q : ℝ×ℝ => ((commutingControlMass m x i q)⁻¹)^(n+1))
    (fun u : ℝ => (parameterFraction u)^n)
  rw [E,commutingSamples,B]
  ring

private theorem commuting_parameter_moment_one :
    (∫ u, parameterFraction u ∂parameterMeasure)=1/6 := by
  let f := fun u : ℝ => u^2/2-u^3/3
  have D (u : ℝ) : HasDerivAt f (parameterFraction u) u := by
    have P := (((hasDerivAt_id u).pow 2).div_const 2).sub (((hasDerivAt_id u).pow 3).div_const 3)
    convert P using 1
    · funext t; rfl
    · norm_num [Pi.pow_apply,id_eq,parameterFraction]; ring
  rw [parameterMeasure,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => D u)
      ((show Continuous parameterFraction from by unfold parameterFraction; fun_prop).intervalIntegrable _ _)]
  norm_num [f]

private theorem commuting_parameter_moment_two :
    (∫ u, (parameterFraction u)^2 ∂parameterMeasure)=1/30 := by
  let f := fun u : ℝ => u^3/3-u^4/2+u^5/5
  have D (u : ℝ) : HasDerivAt f ((parameterFraction u)^2) u := by
    have P := ((((hasDerivAt_id u).pow 3).div_const 3).sub (((hasDerivAt_id u).pow 4).div_const 2)).add
      (((hasDerivAt_id u).pow 5).div_const 5)
    convert P using 1
    · funext t; rfl
    · norm_num [Pi.pow_apply,id_eq,parameterFraction]; ring
  rw [parameterMeasure,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => D u)
      (((show Continuous parameterFraction from by unfold parameterFraction; fun_prop).pow 2).intervalIntegrable _ _)]
  norm_num [f]

theorem actual_commuting_source_local_coefficients (m : ι→ℝ) (M x a b δ z : ℝ)
    (hM : 0≤M) (hx : 0≤x) (hd : 0<δ) (hm : ∀ i,δ≤m i) (hz : 0≤z) :
    let P := commutingPhysicalShear m M x a b δ hM hx hd hm
    let F := fun x => commutingGuideF m M x a b
    ∃ R≥0, R≤z^4*P.inverseMoment 3 ∧
      z*P.response z=F x*z+(deriv F x)*z^2/6+(deriv (deriv F) x)*z^3/60-R := by
  let P := commutingPhysicalShear m M x a b δ hM hx hd hm
  let F := fun x => commutingGuideF m M x a b
  have H := commuting_measured_first_second_guide_coefficients m M x a b δ hm (by linarith)
  have C1 := commuting_physical_inverse_moment m M x a b δ hM hx hd hm 1
  have C2 := commuting_physical_inverse_moment m M x a b δ hM hx hd hm 2
  simp only [pow_one] at C1
  rw [commuting_parameter_moment_one] at C1
  rw [commuting_parameter_moment_two] at C2
  have B := commuting_physical_budget m M x a b δ hM hx hd hm
  have G := shear_response_remainder P z hz
  let r := z^3*(∫ s, ((s^2)*(s+z))⁻¹ ∂P.mu)
  change P.response z=P.mass-z*P.inverseMoment 1+z^2*P.inverseMoment 2-r ∧
    0≤r ∧ r≤z^3*P.inverseMoment 3 at G
  refine ⟨z*r,mul_nonneg hz G.2.1,?_,?_⟩
  · calc
      _ ≤ z*(z^3*P.inverseMoment 3) := mul_le_mul_of_nonneg_left G.2.2 hz
      _ = _ := by ring
  · rw [G.1]
    change z*(P.mass-z*P.inverseMoment 1+z^2*P.inverseMoment 2-r)=
      F x*z+(deriv F x)*z^2/6+(deriv (deriv F) x)*z^3/60-z*r
    rw [C1,C2,B,H.1,H.2]
    ring

theorem actual_commuting_gamma_absolute (m : ι→ℝ) (M x a b δ : ℝ)
    (hM : 0≤M) (hx : 0≤x) (hd : 0<δ) (hm : ∀ i,δ≤m i) :
    let P := commutingPhysicalShear m M x a b δ hM hx hd hm
    (-(P.inverseMoment 1)/2=deriv (fun x => commutingGuideF m M x a b) x/12) := by
  dsimp only
  have C := commuting_physical_inverse_moment m M x a b δ hM hx hd hm 1
  simp only [pow_one] at C
  rw [commuting_parameter_moment_one] at C
  rw [C,(commuting_measured_first_second_guide_coefficients m M x a b δ hm (by linarith)).1]
  ring

#print axioms actual_commuting_gamma_absolute
#print axioms commuting_physical_inverse_moment
#print axioms actual_commuting_source_local_coefficients
end
end SAQG.Full.Dynamics
