import Gravity.Section27ActualPulsePointwise

/-! Original §27 local development, radius-gauge relation, and measured
after-pulse slope. The H constructor using the actual compact specimen
is a separate theorem; this layer assembles the same fixed quiet average. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Filter Function MeasureTheory
open scoped ContDiff Topology Interval
namespace SAQG.Full.Gravity.ProductScreen

local instance actualDevelopmentMeasure : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance actualDevelopmentBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

private theorem actual_pulse_area_derivative_C1
    {I : Set ℝ} (Io : IsOpen I) (A : ℝ→ℝ) (As : ContDiffOn ℝ 2 A I)
    {u : ℝ} (hu : u∈I) : ContDiffAt ℝ 1 (deriv A) u := by
  obtain ⟨B,Bs,Be⟩ := actual_pulse_c2_germ_representative A u
    ((As u hu).contDiffAt (Io.mem_nhds hu))
  have hB : ContDiff ℝ 1 (deriv B) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) B from Bs)).2.2
  exact hB.contDiffAt.congr_of_eventuallyEq (Be.deriv).symm

theorem actual_original_measured_pulse_time_mean_positive
    (P : ActualPulseOnScreen) (Pc : Continuous P) (u : ℝ)
    (hn : ∀ x,0≤P (u,x)) {x : FourCoreScreen} (hx : 0<P (u,x)) :
    0<actualMeasuredPulseMean P u := by
  let _ := CoverPoincare.actual_four_core_screen_compact
  have hc : Continuous (fun x=>P (u,x)) := Pc.comp (continuous_const.prodMk continuous_id)
  have hint : Integrable (fun x=>P (u,x)) actualFourCoreQuietArea :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact actual_open_positive_mean_of_nonzero_pulse actualFourCoreQuietArea _ 
    actual_four_core_quiet_area_positive hc hint hn hx

/-- The physically measured mean is positive if some part of a continuous
nonnegative pulse is illuminated. Integrating the actual ODE gives the
strict original memory formula on any interval contained before caustic. -/
theorem original_actual_developed_pulse_slope_memory
    (I : Set ℝ) (Io : IsOpen I) (F : ℝ) (Fpos : 0<F) (P : ActualPulseOnScreen) (Pc : Continuous P)
    (A : ℝ→ℝ) (As : ContDiffOn ℝ 2 A I) (Ap : ∀ t∈I,0<A t)
    (law : ∀ t∈I,-4*F*A t*deriv (deriv A) t=actualMeasuredPulseMean P t)
    (a b : ℝ) (hab : a<b) (sub : Icc a b⊆I) (rest : deriv A a=0)
    (positive : ∀ t∈Icc a b,∀ x,0≤P (t,x))
    (hit : ∃ t∈Ioo a b,∃ x,0<P (t,x)) :
    deriv A b= -(1/(4*F))*(∫ t in a..b,actualMeasuredPulseMean P t/A t) ∧ deriv A b<0 := by
  have hM : Continuous (actualMeasuredPulseMean P) :=
    AreaODE.original_actual_prescribed_quiet_mean_continuous P Pc
  have d (t : ℝ) (ht : t∈Icc a b) : ContDiffAt ℝ 1 (deriv A) t :=
    actual_pulse_area_derivative_C1 Io A As (sub ht)
  apply original_nontrivial_pulse_exact_slope_memory F A (actualMeasuredPulseMean P) a b hab Fpos
    (fun t ht=>Ap t (sub ht)) (As.continuousOn.mono sub) hM.continuousOn
    (fun t ht=>(d t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(d t (Ioo_subset_Icc_self ht)).differentiableAt (by simp)) _ _
    (fun t ht=>law t (sub (Ioo_subset_Icc_self ht))) rest
  · intro t ht
    exact div_nonneg (integral_nonneg (positive t ht)) actual_four_core_quiet_area_positive.le
  · obtain ⟨t,ht,x,hx⟩ := hit
    have ht' := Ioo_subset_Icc_self ht
    exact ⟨t,ht',actual_original_measured_pulse_time_mean_positive P Pc t (positive t ht') hx⟩

theorem original_actual_post_pulse_slope_unchanged
    (I : Set ℝ) (Io : IsOpen I) (F : ℝ) (Fpos : 0<F) (P : ActualPulseOnScreen)
    (A : ℝ→ℝ) (As : ContDiffOn ℝ 2 A I) (Ap : ∀ t∈I,0<A t)
    (law : ∀ t∈I,-4*F*A t*deriv (deriv A) t=actualMeasuredPulseMean P t)
    (a b : ℝ) (sub : uIcc a b⊆I)
    (quiet : ∀ t∈uIcc a b,∀ x,P (t,x)=0) :
    deriv A b=deriv A a := by
  apply actual_quiet_post_pulse_slope (deriv A) a b
  intro t ht
  have h := law t (sub ht)
  have hZ : actualMeasuredPulseMean P t=0 := by
    simp [actualMeasuredPulseMean,quietMean,quiet t ht]
  rw [hZ,mul_eq_zero] at h
  have hN : -4*F*A t≠0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) Fpos.ne') (Ap t (sub ht)).ne'
  have hD := (actual_pulse_area_derivative_C1 Io A As (sub ht)).differentiableAt (by simp)
  simpa only [h.resolve_left hN] using hD.hasDerivAt

theorem original_actual_joint_contrast_axial_gauge_local
    (I : Set ℝ) (Io : IsOpen I) (Ic : OrdConnected I)
    (F : ℝ) (Fpos : 0<F) (P U V : ActualPulseOnScreen) (Pc : Continuous P)
    (hU : ActualJointQuietCartesianContrast I F P U) (hV : ActualJointQuietCartesianContrast I F P V)
    (p₀ : FourCoreScreen) (a : ℝ) (ha : a∈I) :
    let δ := fun t=>U (t,p₀)-V (t,p₀)
    let shiftR := fun t=>∫ x in a..t,δ x/2
    (∀ t∈I,∀ p,U (t,p)=V (t,p)+δ t) ∧
    (∀ t∈I,HasDerivAt shiftR (δ t/2) t) ∧
    ∀ t∈I,∀ p du dr,-2*du*(dr+(δ t/2)*du)+U (t,p)*du^2=-2*du*dr+V (t,p)*du^2 := by
  let δ := fun t=>U (t,p₀)-V (t,p₀)
  have hδ : ContinuousOn δ I := by
    exact (hU.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht=>⟨ht,mem_univ _⟩)).sub
      (hV.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ ht=>⟨ht,mem_univ _⟩))
  have hShift (t : ℝ) (ht : t∈I) (p : FourCoreScreen) : U (t,p)=V (t,p)+δ t := by
    have h₁ := actual_joint_cartesian_pulse_is_native_contrast I F P U Pc hU ht
    have h₂ := actual_joint_cartesian_pulse_is_native_contrast I F P V Pc hV ht
    obtain ⟨c,hc,_⟩ := original_actual_quiet_classical_unique_mod_axial_shift F Fpos.ne'
      _ _ _ h₁ h₂
    have h₀ : δ t=c := by
      change U (t,p₀)-V (t,p₀)=c
      have ch : U (t,p₀)=V (t,p₀)+c := hc p₀
      linarith only [ch]
    rw [h₀]
    exact hc p
  refine ⟨hShift,?_,?_⟩
  · intro t ht
    let f : ℝ→ℝ := fun x=>δ x/2
    have hc : ContinuousOn f I := hδ.div_const 2
    have ct : ContinuousAt f t := (hc t ht).continuousAt (Io.mem_nhds ht)
    exact intervalIntegral.integral_hasDerivAt_right
      (hc.mono (Ic.uIcc_subset ha ht)).intervalIntegrable
      (ContinuousOn.stronglyMeasurableAtFilter Io hc t ht)
      ct
  · intro t ht p du dr
    rw [hShift t ht p]
    simpa only [div_mul_eq_mul_div] using actual_height_shift_axial_line (V (t,p)) (δ t) du dr

/-- The genuine fixed-screen area IVP is fed by the very same physical
quiet area average that defines the solution H. Tensor conclusions apply
on the obtained interval intersected with the admissible H-time set. -/
theorem original_actual_quiet_pulse_develops_from_rest
    (I : Set ℝ) (Io : IsOpen I) (F u₀ : ℝ) (Fpos : 0<F) (uI : u₀∈I)
    (P H : ActualPulseOnScreen) (Pc : Continuous P)
    (sol : ActualJointQuietCartesianContrast I F P H) :
    ∃ d>0,d≤1 ∧
      let J := I ∩ Ioo (u₀-d) (u₀+d)
      u₀∈J ∧ ∃ A : ℝ→ℝ, ContDiffOn ℝ 2 A J ∧ A u₀=1 ∧ deriv A u₀=0 ∧
        (∀ u∈J,(1/2≤A u ∧ A u≤3/2 ∧ |deriv A u|≤1/2) ∧
          -4*F*A u*deriv (deriv A) u=actualMeasuredPulseMean P u) ∧
        ∀ u∈J,∀ r j,∀ z∈actualConformalParameterDomain j,
          Nonempty (ActualOriginalPulseTensorAt j F P H A u r z) := by
  obtain ⟨d,hd,hd₁,A,As,rest₁,rest₀,law⟩ :=
    AreaODE.original_actual_prescribed_closed_pulse_local_area F u₀ P Fpos Pc
  let J := I ∩ Ioo (u₀-d) (u₀+d)
  have Js : ContDiffOn ℝ 2 A J := As.mono inter_subset_right
  have subH : ActualJointQuietCartesianContrast J F P H :=
    ⟨sol.continuous.mono (fun _ ht=>⟨ht.1.1,ht.2⟩),
      fun j u hu z hz=>sol.smoothAt j u hu.1 z hz,
      fun j u hu z hz=>sol.equation j u hu.1 z hz⟩
  refine ⟨d,hd,hd₁,⟨uI,by constructor <;> linarith⟩,A,Js,rest₁,rest₀,
    fun u hu=>law u hu.2,?_⟩
  intro u hu r j z hz
  exact original_actual_quiet_pulse_pointwise_tensor J F Fpos P H subH A
    (Io.inter isOpen_Ioo) Js (fun t ht=>lt_of_lt_of_le (by norm_num) (law t ht.2).1.1)
    (fun t ht=>(law t ht.2).2) j hu r hz

#print axioms actual_original_measured_pulse_time_mean_positive
#print axioms original_actual_developed_pulse_slope_memory
#print axioms original_actual_post_pulse_slope_unchanged
#print axioms original_actual_joint_contrast_axial_gauge_local
#print axioms original_actual_quiet_pulse_develops_from_rest
end SAQG.Full.Gravity.ProductScreen
