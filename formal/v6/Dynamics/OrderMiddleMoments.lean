import Dynamics.OrderMeasuredMomentTail
import Dynamics.OrderPhysicalOrder

/-! Actual order of all higher effective-time moments of the common
measured stochastic chart, with a uniform real positive gap
dominator through the full total-time integration. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped ENNReal Nat
namespace SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : SFinite ringTime := by unfold ringTime; infer_instance
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

def measuredPairMomentDensity (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c : ℝ) (n : ℕ) (r : ℝ×ℝ) : ℝ≥0∞ :=
  measuredTimeWeight S c r.2 *
    actualTwoLegExpectation S hr hs (r.2*(1-r.1)) (r.2*r.1)
      (fun q => ENNReal.ofReal (measuredResolvedMomentKernel n q))

def measuredNuMomentDensity (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c : ℝ) (n : ℕ) (r : ℝ×ℝ) : ℝ≥0∞ :=
  measuredTimeWeight S c r.2 *
    actualTwoLegExpectation S hr hs (r.2*(1-r.1)) (r.2*r.1)
      (fun q => ENNReal.ofReal (measuredComplianceMomentKernel (r.2*(1-r.1)) (r.2*r.1) n q))

theorem measuredPairMomentDensity_measurable (S : SpectralPort ι)
    (hr : (schurGuideR S).PosDef) (hs : baseVisibleSpread S) (c : ℝ) (n : ℕ) :
    Measurable (measuredPairMomentDensity S hr hs c n) := by
  unfold measuredPairMomentDensity
  let t := fun r : ℝ×ℝ => r.2*(1-r.1)
  let u := fun r : ℝ×ℝ => r.2*r.1
  have ht : Measurable t := by unfold t; fun_prop
  have hu : Measurable u := by unfold u; fun_prop
  have hW : Measurable (fun r : ℝ×ℝ => measuredTimeWeight S c r.2) := by
    unfold measuredTimeWeight properTimeTwoLeg; fun_prop
  have hF : Measurable (fun r : (ℝ×ℝ)×(ℝ×ℝ) => ENNReal.ofReal (measuredResolvedMomentKernel n r.2)) := by
    unfold measuredResolvedMomentKernel harmonicProperTime; fun_prop
  exact hW.mul (actualTwoLegExpectation_measurable S hr hs t u _ ht hu hF)

theorem measuredNuMomentDensity_measurable (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c : ℝ) (n : ℕ) : Measurable (measuredNuMomentDensity S hr hs c n) := by
  unfold measuredNuMomentDensity
  let t := fun r : ℝ×ℝ => r.2*(1-r.1)
  let u := fun r : ℝ×ℝ => r.2*r.1
  have ht : Measurable t := by unfold t; fun_prop
  have hu : Measurable u := by unfold u; fun_prop
  have hW : Measurable (fun r : ℝ×ℝ => measuredTimeWeight S c r.2) := by
    unfold measuredTimeWeight properTimeTwoLeg; fun_prop
  have hF : Measurable (fun r : (ℝ×ℝ)×(ℝ×ℝ) => ENNReal.ofReal
      (measuredComplianceMomentKernel (t r.1) (u r.1) n r.2)) := by
    unfold measuredComplianceMomentKernel harmonicProperTime; fun_prop
  exact hW.mul (actualTwoLegExpectation_measurable S hr hs t u _ ht hu hF)

private theorem measuredTimeMomentExpectation_bound (S : SpectralPort ι)
    (hr : (schurGuideR S).PosDef) (hs : baseVisibleSpread S) (t u ε A : ℝ)
    (n : ℕ) (ht : 0 < t) (hu : 0 < u) (hε : 0 < ε)
    (hεr : ∀ i, 0 < (measuredJumpRates S hr hs).scale i-ε)
    (hExp : (measuredJumpRates S hr hs).positiveExponent ε ≤ A/2) :
    actualTwoLegExpectation S hr hs t u (fun q => ENNReal.ofReal (measuredResolvedMomentKernel n q)) ≤
      ENNReal.ofReal (((↑((n)!):ℝ)/ε^n)/(t+u)*Real.exp ((t+u)*(A/2))) := by
  let C := ((↑((n)!):ℝ)/ε^n)/(t+u)
  have hC : 0 ≤ C := by unfold C; positivity
  let μ := (measuredTimeLaw S hr hs t).prod (measuredTimeLaw S hr hs u)
  let E := fun q : ℝ×ℝ => ENNReal.ofReal (Real.exp (ε*(q.1+q.2)))
  have hE : Measurable E := by unfold E; fun_prop
  have K (q : ℝ×ℝ) (hqt : t ≤ q.1) (hqu : u ≤ q.2) :
      measuredResolvedMomentKernel n q ≤ C*Real.exp (ε*(q.1+q.2)) := by
    have ha := ht.trans_le hqt
    have hb := hu.trans_le hqu
    have hH : 0 ≤ harmonicProperTime q.1 q.2 :=
      (harmonicProperTime_pos q.1 q.2 ha hb).le
    have hu₀ : 0 < t+u := add_pos ht hu
    unfold measuredResolvedMomentKernel
    calc
      _ ≤ (harmonicProperTime q.1 q.2)^n/(t+u) :=
        div_le_div_of_nonneg_left (pow_nonneg hH _) hu₀ (add_le_add hqt hqu)
      _ ≤ (((↑((n)!):ℝ)/ε^n)*Real.exp (ε*(q.1+q.2)))/(t+u) :=
        div_le_div_of_nonneg_right ((pow_le_pow_left₀ hH (harmonicProperTime_le_total _ _ ha hb) _).trans
          (measuredPower_le_small_exp n ε (q.1+q.2) hε (add_pos ha hb).le)) hu₀.le
      _ = _ := by unfold C; ring
  change (∫⁻ q, ENNReal.ofReal (measuredResolvedMomentKernel n q) ∂μ) ≤
    ENNReal.ofReal (C*Real.exp ((t+u)*(A/2)))
  calc
    _ ≤ ∫⁻ q, ENNReal.ofReal C * E q ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [actualMeasuredTime_order_support S hr hs t u] with q hq
      unfold E
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (K q hq.1 hq.2)
    _ = ENNReal.ofReal C * ENNReal.ofReal
        (Real.exp ((t+u)*(measuredJumpRates S hr hs).positiveExponent ε)) := by
      rw [lintegral_const_mul _ hE]
      congr 1
      exact actualMeasuredTime_sum_exponential S hr hs t u ε ht.le hu.le hεr
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left hExp (add_pos ht hu).le)) hC)

theorem measuredPairMomentDensity_bound (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c u T ε : ℝ) (n : ℕ) (hu : u ∈ Ioo (0:ℝ) 1)
    (hT : 0 < T) (hε : 0 < ε) (hεr : ∀ i, 0 < (measuredJumpRates S hr hs).scale i-ε)
    (hExp : (measuredJumpRates S hr hs).positiveExponent ε ≤ (reciprocalMeasuredPort S 0+c)/2) :
    measuredPairMomentDensity S hr hs c n (u,T) ≤
      ENNReal.ofReal (((↑((n)!):ℝ)/ε^n)*Real.exp (-(reciprocalMeasuredPort S 0+c)/2*T)) := by
  let t := T*(1-u)
  let v := T*u
  let A := reciprocalMeasuredPort S 0+c
  let C := (↑((n)!):ℝ)/ε^n
  have ht : 0 < t := mul_pos hT (sub_pos.2 hu.2)
  have hv : 0 < v := mul_pos hT hu.1
  have hTv : t+v=T := by unfold t v; ring
  have h := measuredTimeMomentExpectation_bound S hr hs t v ε A n ht hv hε hεr hExp
  rw [hTv] at h
  change measuredTimeWeight S c T *
    actualTwoLegExpectation S hr hs t v (fun q => ENNReal.ofReal (measuredResolvedMomentKernel n q)) ≤ _
  calc
    _ ≤ measuredTimeWeight S c T * ENNReal.ofReal (C/T*Real.exp (T*(A/2))) :=
      mul_le_mul_right h _
    _ ≤ _ := by
      unfold measuredTimeWeight properTimeTwoLeg
      change ENNReal.ofReal (T*Real.exp (-T*A))*ENNReal.ofReal (C/T*Real.exp (T*(A/2))) ≤ _
      rw [← ENNReal.ofReal_mul (mul_nonneg hT.le (Real.exp_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      change (T*Real.exp (-T*A))*(C/T*Real.exp (T*(A/2))) ≤ C*Real.exp (-A/2*T)
      rw [show (T*Real.exp (-T*A))*(C/T*Real.exp (T*(A/2))) =
        (T*(C/T))*(Real.exp (-T*A)*Real.exp (T*(A/2))) by ring,
        ← Real.exp_add,show -T*A+T*(A/2)=-A/2*T by ring,
        mul_comm T,div_mul_cancel₀ _ hT.ne']

theorem actualMeasuredMomentDensity_strict (S : SpectralPort ι)
    (hr : (schurGuideR S).PosDef) (hs : baseVisibleSpread S) (c u T : ℝ) (n : ℕ)
    (hu : u ∈ Ioo (0:ℝ) 1) (hT : 0 < T) (hn : n ≠ 0) :
    measuredNuMomentDensity S hr hs c n (u,T) < measuredPairMomentDensity S hr hs c n (u,T) := by
  let t := T*(1-u)
  let v := T*u
  let μ := (measuredTimeLaw S hr hs t).prod (measuredTimeLaw S hr hs v)
  have ht : 0 < t := mul_pos hT (sub_pos.2 hu.2)
  have hv : 0 < v := mul_pos hT hu.1
  let Q := measuredJumpRates S hr hs
  obtain ⟨ε,hε,hεR,_⟩ := Q.small_exponentialMoment 1 zero_lt_one
  obtain ⟨hI,hJ⟩ := measuredConditional_moment_integrability S hr hs t v ε n ht hv hε hεR
  have hI₀ : ∀ᵐ q ∂μ, 0 ≤ measuredResolvedMomentKernel n q := by
    filter_upwards [actualMeasuredTime_order_support S hr hs t v] with q hq
    exact div_nonneg (pow_nonneg (harmonicProperTime_pos _ _ (ht.trans_le hq.1) (hv.trans_le hq.2)).le _)
      (add_pos (ht.trans_le hq.1) (hv.trans_le hq.2)).le
  have hJ₀ : ∀ᵐ q ∂μ, 0 ≤ measuredComplianceMomentKernel t v n q := by
    filter_upwards [actualMeasuredTime_order_support S hr hs t v] with q hq
    exact div_nonneg (pow_nonneg (harmonicProperTime_pos _ _ ht hv).le _)
      (add_pos (ht.trans_le hq.1) (hv.trans_le hq.2)).le
  have H := actualMeasuredConditional_moment_order S hr hs t v n ht hv hn
  have H' : (∫⁻ q, ENNReal.ofReal (measuredComplianceMomentKernel t v n q) ∂μ) <
      ∫⁻ q, ENNReal.ofReal (measuredResolvedMomentKernel n q) ∂μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hI hI₀,← ofReal_integral_eq_lintegral_ofReal hJ hJ₀]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (integral_nonneg_of_ae hJ₀)).2 H
  exact ENNReal.mul_lt_mul_right
    (ENNReal.ofReal_pos.2 (mul_pos hT (Real.exp_pos _))).ne' ENNReal.ofReal_ne_top H'

private theorem midpointMoment_lintegral_strict (f g : ℝ×ℝ→ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g)
    (hFinite : (∫⁻ r, g r ∂(parameterMeasure.prod ringTime)) ≠ ∞)
    (h : ∀ᵐ r ∂(parameterMeasure.prod ringTime), f r<g r) :
    (∫⁻ r, f r ∂(parameterMeasure.prod ringTime)) < ∫⁻ r, g r ∂(parameterMeasure.prod ringTime) := by
  let μ := parameterMeasure.prod ringTime
  have hμ : μ ≠ 0 := by
    intro H
    have h : μ univ=∞ := by
      unfold μ ringTime
      rw [Measure.prod_apply MeasurableSet.univ]
      simp [Real.volume_Ioi]
    have hz : (0 : Measure (ℝ×ℝ)) univ=0 := by simp
    rw [H,hz] at h
    exact ENNReal.zero_ne_top h
  letI : NeZero μ := ⟨hμ⟩
  have hF : (∫⁻ r, f r ∂μ) ≠ ∞ :=
    ne_of_lt ((lintegral_mono_ae (h.mono (fun _ h => h.le))).trans_lt (lt_top_iff_ne_top.2 hFinite))
  by_contra! hb
  have hN : (∫⁻ r, g r-f r ∂μ)=0 := by
    rw [lintegral_sub hf hF (h.mono (fun _ h => h.le)),tsub_eq_zero_of_le hb]
  have he := (lintegral_eq_zero_iff (show Measurable (fun r => g r-f r) by fun_prop)).1 hN
  obtain ⟨r,hr,hz⟩ := (h.and he).exists
  exact (ne_of_gt (tsub_pos_of_lt hr)) hz

/-- The complete actual measured chart moment comparison at each
contact: both uncut moments are finite, and every positive order has
strictly larger pair effective time than physical compliance time. -/
theorem actualMeasuredChart_higherMomentOrder (S : SpectralPort ι)
    (hr : (schurGuideR S).PosDef) (hs : baseVisibleSpread S) (c : ℝ) (n : ℕ)
    (hc : 0 ≤ c) (hn : n ≠ 0) :
    let ν := parameterMeasure.prod ringTime
    (∫⁻ r, measuredNuMomentDensity S hr hs c n r ∂ν) <
      ∫⁻ r, measuredPairMomentDensity S hr hs c n r ∂ν ∧
      (∫⁻ r, measuredPairMomentDensity S hr hs c n r ∂ν) < ∞ := by
  intro ν
  let A := reciprocalMeasuredPort S 0+c
  have hA : 0 < A := add_pos_of_pos_of_nonneg (reciprocalMeasuredPort_pos S 0 le_rfl) hc
  let Q := measuredJumpRates S hr hs
  obtain ⟨ε,hε,hεR,hεA⟩ := Q.small_exponentialMoment A hA
  let C := (↑((n)!):ℝ)/ε^n
  let f := measuredNuMomentDensity S hr hs c n
  let g := measuredPairMomentDensity S hr hs c n
  have hf : Measurable f := measuredNuMomentDensity_measurable S hr hs c n
  have hg : Measurable g := measuredPairMomentDensity_measurable S hr hs c n
  have hSet : MeasurableSet ((Ioo (0:ℝ) 1).prod (Ioi (0:ℝ))) := measurableSet_Ioo.prod measurableSet_Ioi
  have hP : ∀ᵐ r ∂ν, r.1 ∈ Ioo (0:ℝ) 1 ∧ r.2 ∈ Ioi (0:ℝ) :=
    (Measure.ae_prod_iff_ae_ae hSet).2
      (parameter_ae.mono (fun _ hu => ringTime_ae.mono (fun _ ht => ⟨hu,ht⟩)))
  have hLt : ∀ᵐ r ∂ν, f r<g r := by
    filter_upwards [hP] with r h
    exact actualMeasuredMomentDensity_strict S hr hs c r.1 r.2 n h.1 h.2 hn
  have hFin : (∫⁻ r, g r ∂ν) < ∞ := by
    calc
      _ ≤ ∫⁻ r, ENNReal.ofReal (C*Real.exp (-A/2*r.2)) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hP] with r h
        exact measuredPairMomentDensity_bound S hr hs c r.1 r.2 ε n h.1 h.2 hε hεR hεA
      _ < ∞ := by
        have hM : Measurable (fun t : ℝ => ENNReal.ofReal (C*Real.exp (-A/2*t))) := by fun_prop
        have hE : (∫⁻ r, ENNReal.ofReal (C*Real.exp (-A/2*r.2)) ∂ν) =
            ∫⁻ u, ∫⁻ t, ENNReal.ofReal (C*Real.exp (-A/2*t)) ∂ringTime ∂parameterMeasure :=
          lintegral_prod _ (hM.comp measurable_snd).aemeasurable
        rw [hE,lintegral_const,measure_univ,mul_one]
        have hI : Integrable (fun t : ℝ => C*Real.exp (-A/2*t)) ringTime :=
          (integrableOn_exp_mul_Ioi (a:= -A/2) (by linarith) 0).const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun _ => by unfold C; positivity))]
        exact ENNReal.ofReal_lt_top
  exact ⟨midpointMoment_lintegral_strict f g hf hg hFin.ne hLt,hFin⟩

#print axioms actualMeasuredChart_higherMomentOrder
end SAQG.Full.Dynamics
