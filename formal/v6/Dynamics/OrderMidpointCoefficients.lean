import Dynamics.OrderMidpointSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The midpoint's genuine finite-support proper-time moments are
the actual convergent gapped Gaussian response coefficients, not
an order inferred merely by expanding a strict finite-z inequality. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped ENNReal Nat
namespace SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : SFinite ringTime := by unfold ringTime; infer_instance
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

private theorem positive_phase_integral_series {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (τ : α → ℝ) (ε z : ℝ) (hτ : Measurable τ) (hτ₀ : ∀ x, 0 ≤ τ x)
    (hz : abs z < ε) (hE : Integrable (fun x => Real.exp (ε*τ x)) μ) :
    HasSum (fun n : ℕ => (-z)^n/(n)!*(∫ x, (τ x)^n ∂μ))
      (∫ x, Real.exp (-z*τ x) ∂μ) := by
  let F := fun n x => (-z*τ x)^n/(n)!
  let B := fun n x => (abs z*τ x)^n/(n)!
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) μ := by unfold F; fun_prop
  have hFB (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ B n x :=
    Eventually.of_forall (fun x => by
      unfold F B
      simp only [Real.norm_eq_abs,abs_div,abs_pow,abs_mul,abs_neg,abs_of_nonneg (hτ₀ x),
        abs_of_nonneg (show (0:ℝ) ≤ (↑((n)!):ℝ) from Nat.cast_nonneg _),le_refl])
  have hBS (x : α) : HasSum (fun n => B n x) (Real.exp (abs z*τ x)) := by
    unfold B
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hBI : Integrable (fun x => ∑' n, B n x) μ := by
    simp_rw [fun x => (hBS x).tsum_eq]
    refine hE.mono' (by fun_prop) ?_
    exact Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hz.le (hτ₀ x)))
  have hFS (x : α) : HasSum (fun n => F n x) (Real.exp (-z*τ x)) := by
    unfold F
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h := hasSum_integral_of_dominated_convergence B hFm hFB
    (Eventually.of_forall (fun x => (hBS x).summable)) hBI (Eventually.of_forall hFS)
  have hEq (n : ℕ) : (∫ x, F n x ∂μ) = (-z)^n/(n)!*(∫ x, (τ x)^n ∂μ) := by
    have he (x : α) : F n x = (-z)^n/(n)!*(τ x)^n := by
      unfold F
      rw [mul_pow]
      ring
    simp_rw [he,integral_const_mul]
  simpa only [hEq] using h

theorem measuredCommon_exp_integrable (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c : ℝ) (hc : 0 ≤ c) :
    ∃ ε > 0, Integrable (fun r => Real.exp (ε*measuredResolvedEffectiveTime r)) (measuredCommonMeasure S hr hs c) ∧
      Integrable (fun r => Real.exp (ε*measuredComplianceEffectiveTime r)) (measuredCommonMeasure S hr hs c) := by
  let A := reciprocalMeasuredPort S 0+c
  have hA : 0 < A := add_pos_of_pos_of_nonneg (reciprocalMeasuredPort_pos S 0 le_rfl) hc
  let Q := measuredJumpRates S hr hs
  obtain ⟨ε,hε,hεR,hεA⟩ := Q.small_exponentialMoment A hA
  let μ := measuredCommonMeasure S hr hs c
  let F := fun h : ℝ => ENNReal.ofReal (Real.exp (ε*h))
  have hF : Measurable F := by unfold F; fun_prop
  have H (resolved : Bool) :
      let τ := if resolved then measuredResolvedEffectiveTime else measuredComplianceEffectiveTime
      (∫⁻ r, F (τ r) ∂μ) < ∞ := by
    intro τ
    change (∫⁻ r, F (τ r) ∂measuredCommonMeasure S hr hs c)<_
    rw [common_lintegral_harmonic_chart S hr hs c F hF resolved]
    calc
      _ ≤ ∫⁻ u, ∫⁻ T, ENNReal.ofReal (Real.exp (-A/2*T)) ∂ringTime ∂parameterMeasure := by
        apply lintegral_mono_ae
        filter_upwards [parameter_ae] with u hu
        apply lintegral_mono_ae
        filter_upwards [ringTime_ae] with T hT
        let t := T*(1-u)
        let v := T*u
        have ht : 0 < t := mul_pos hT (sub_pos.2 hu.2)
        have hv : 0 < v := mul_pos hT hu.1
        have hTv : t+v=T := by unfold t v; ring
        let E := fun q : ℝ×ℝ => ENNReal.ofReal (Real.exp (ε*(q.1+q.2)))
        have hE : Measurable E := by unfold E; fun_prop
        have hB : actualTwoLegExpectation S hr hs t v
            (fun q => ENNReal.ofReal ((q.1+q.2)⁻¹)*F
              (if resolved then harmonicProperTime q.1 q.2 else harmonicProperTime t v)) ≤
            ENNReal.ofReal (T⁻¹)*ENNReal.ofReal (Real.exp (T*(A/2))) := by
          calc
            _ ≤ actualTwoLegExpectation S hr hs t v (fun q => ENNReal.ofReal (T⁻¹)*E q) := by
              unfold actualTwoLegExpectation
              apply lintegral_mono_ae
              filter_upwards [actualMeasuredTime_order_support S hr hs t v] with q hq
              have hq₁ := ht.trans_le hq.1
              have hq₂ := hv.trans_le hq.2
              have hH : (if resolved then harmonicProperTime q.1 q.2 else harmonicProperTime t v) ≤
                  q.1+q.2 := by
                cases resolved
                · exact (harmonicProperTime_mono _ _ _ _ ht hv hq.1 hq.2).trans
                    (harmonicProperTime_le_total _ _ hq₁ hq₂)
                · exact harmonicProperTime_le_total _ _ hq₁ hq₂
              have hInv := inv_anti₀ (add_pos ht hv) (add_le_add hq.1 hq.2)
              rw [hTv] at hInv
              unfold F E
              gcongr
            _ = ENNReal.ofReal (T⁻¹)*ENNReal.ofReal (Real.exp ((t+v)*Q.positiveExponent ε)) := by
              unfold actualTwoLegExpectation
              rw [lintegral_const_mul _ hE]
              congr 1
              exact actualMeasuredTime_sum_exponential S hr hs t v ε ht.le hv.le hεR
            _ ≤ _ := by
              rw [hTv]
              gcongr
        apply le_trans (mul_le_mul_right hB (measuredTimeWeight S c T))
        unfold measuredTimeWeight properTimeTwoLeg
        change ENNReal.ofReal (T*Real.exp (-T*A))*(ENNReal.ofReal (T⁻¹)*
          ENNReal.ofReal (Real.exp (T*(A/2)))) ≤ _
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hT.le),← ENNReal.ofReal_mul (mul_nonneg hT.le (Real.exp_nonneg _))]
        apply ENNReal.ofReal_le_ofReal
        rw [show (T*Real.exp (-T*A))*(T⁻¹*Real.exp (T*(A/2))) =
          (T*T⁻¹)*(Real.exp (-T*A)*Real.exp (T*(A/2))) by ring,
          mul_inv_cancel₀ hT.ne',one_mul,← Real.exp_add,show -T*A+T*(A/2)=-A/2*T by ring]
      _ < ∞ := by
        rw [lintegral_const,measure_univ,mul_one]
        have hI : Integrable (fun t : ℝ => Real.exp (-A/2*t)) ringTime :=
          integrableOn_exp_mul_Ioi (a:= -A/2) (by linarith) 0
        rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun _ => Real.exp_nonneg _))]
        exact ENNReal.ofReal_lt_top
  refine ⟨ε,hε,?_⟩
  constructor
  · have h := H true
    simp only [if_true] at h
    have hM : Measurable (fun r => F (measuredResolvedEffectiveTime r)) :=
      hF.comp (by unfold measuredResolvedEffectiveTime harmonicProperTime; fun_prop)
    have hI := integrable_toReal_of_lintegral_ne_top hM.aemeasurable h.ne
    simpa only [F,ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hI
  · have h := H false
    simp only [Bool.false_eq_true,if_false] at h
    have hM : Measurable (fun r => F (measuredComplianceEffectiveTime r)) :=
      hF.comp (by unfold measuredComplianceEffectiveTime harmonicProperTime; fun_prop)
    have hI := integrable_toReal_of_lintegral_ne_top hM.aemeasurable h.ne
    simpa only [F,ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hI

theorem actual_pair_nu_series_at_same_gap (S : SpectralPort ι)
    (hr : (schurGuideR S).PosDef) (hs : baseVisibleSpread S)
    (c δ : ℝ) (hc : 0 ≤ c) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    ∃ ε > 0, ∀ z ∈ Ico (0:ℝ) ε,
      let μ := measuredCommonMeasure S hr hs c
      HasSum
        (fun n : ℕ => (-z)^n/(n)!*(∫ r, (measuredResolvedEffectiveTime r)^n ∂μ))
        ((loadedFixedMeasure S c δ hc hd hg).response z) ∧
      HasSum
        (fun n : ℕ => (-z)^n/(n)!*(∫ r, (measuredComplianceEffectiveTime r)^n ∂μ))
        (literalComplianceRadial S.dynamics c z) := by
  obtain ⟨ε,hε,hI,hJ⟩ := measuredCommon_exp_integrable S hr hs c hc
  refine ⟨ε,hε,?_⟩
  intro z hz μ
  let τ := measuredResolvedEffectiveTime
  let η := measuredComplianceEffectiveTime
  have hτ : Measurable τ := by unfold τ measuredResolvedEffectiveTime harmonicProperTime; fun_prop
  have hη : Measurable η := by unfold η measuredComplianceEffectiveTime harmonicProperTime; fun_prop
  have hτ₀ (r : MeasuredClockPair) : 0 ≤ τ r := le_max_left _ _
  have hη₀ (r : MeasuredClockPair) : 0 ≤ η r := le_max_left _ _
  have hz' : abs z<ε := by
    rw [abs_of_nonneg hz.1]
    exact hz.2
  have hA := positive_phase_integral_series μ τ ε z hτ hτ₀ hz' hI
  have hB := positive_phase_integral_series μ η ε z hη hη₀ hz' hJ
  have hτE : Integrable (fun r => Real.exp (-z*τ r)) μ := by
    refine hI.mono' (by fun_prop) ?_
    exact Eventually.of_forall (fun r => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [hz.1]) (hτ₀ r)))
  have hηE : Integrable (fun r => Real.exp (-z*η r)) μ := by
    refine hJ.mono' (by fun_prop) ?_
    exact Eventually.of_forall (fun r => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [hz.1]) (hη₀ r)))
  have hN : 0 ≤ (loadedFixedMeasure S c δ hc hd hg).response z := by
    unfold PositiveShearMeasure.response
    apply integral_nonneg_of_ae
    filter_upwards [(loadedFixedMeasure S c δ hc hd hg).gap] with s hs
    have h := (loadedFixedMeasure S c δ hc hd hg).gap_pos.trans_le hs
    exact div_nonneg h.le (add_nonneg h.le hz.1)
  have hN' : 0 ≤ literalComplianceRadial S.dynamics c z :=
    integral_nonneg (fun _ => integral_nonneg (fun _ => inv_nonneg.2 (sq_nonneg _)))
  have hp := common_laplace_pair_eq S hr hs c z
  have hq := common_laplace_nu_eq S hr hs c z
  change (∫⁻ r, ENNReal.ofReal (Real.exp (-z*τ r)) ∂μ) = _ at hp
  change (∫⁻ r, ENNReal.ofReal (Real.exp (-z*η r)) ∂μ) = _ at hq
  rw [← ofReal_integral_eq_lintegral_ofReal hτE (Eventually.of_forall (fun _ => Real.exp_nonneg _)),
    ← Real.sq_sqrt hz.1,← measuredPairResponse_eq_chart S hr hs c δ (Real.sqrt z) hc hd hg,
    Real.sq_sqrt hz.1] at hp
  rw [← ofReal_integral_eq_lintegral_ofReal hηE (Eventually.of_forall (fun _ => Real.exp_nonneg _)),
    ← measuredRadialNu_eq_chart S hr hs c z hc hz.1,measuredRadialNu_eq_literal_real S c δ z hd hc hz.1 hg] at hq
  have hp' := congrArg ENNReal.toReal hp
  have hq' := congrArg ENNReal.toReal hq
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun _ => Real.exp_nonneg _)),ENNReal.toReal_ofReal hN] at hp'
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun _ => Real.exp_nonneg _)),ENNReal.toReal_ofReal hN'] at hq'
  rw [hp'] at hA
  rw [hq'] at hB
  exact ⟨hA,hB⟩

theorem actual_midpoint_positive_coefficient_order (S : SpectralPort ι)
    (hr : (schurGuideR S).PosDef) (hs : baseVisibleSpread S) (c : ℝ) (n : ℕ)
    (hc : 0 ≤ c) (hn : n ≠ 0) :
    let μ := measuredCommonMeasure S hr hs c
    (∫ r, (measuredComplianceEffectiveTime r)^n ∂μ)/(↑((n)!):ℝ) <
      (∫ r, (measuredResolvedEffectiveTime r)^n ∂μ)/(↑((n)!):ℝ) := by
  intro μ
  obtain ⟨ε,hε,hP,hN⟩ := measuredCommon_exp_integrable S hr hs c hc
  let p := measuredResolvedEffectiveTime
  let ν := measuredComplianceEffectiveTime
  have hp : Measurable p := by unfold p measuredResolvedEffectiveTime harmonicProperTime; fun_prop
  have hν : Measurable ν := by unfold ν measuredComplianceEffectiveTime harmonicProperTime; fun_prop
  have h₀ (r : MeasuredClockPair) : 0 ≤ p r := le_max_left _ _
  have h₁ (r : MeasuredClockPair) : 0 ≤ ν r := le_max_left _ _
  have hPI : Integrable (fun r => (p r)^n) μ := by
    refine (hP.const_mul ((↑((n)!):ℝ)/ε^n)).mono' (by fun_prop) ?_
    exact Eventually.of_forall (fun r => by
      rw [Real.norm_of_nonneg (pow_nonneg (h₀ r) _)]
      exact measuredPower_le_small_exp _ _ _ hε (h₀ r))
  have hNI : Integrable (fun r => (ν r)^n) μ := by
    refine (hN.const_mul ((↑((n)!):ℝ)/ε^n)).mono' (by fun_prop) ?_
    exact Eventually.of_forall (fun r => by
      rw [Real.norm_of_nonneg (pow_nonneg (h₁ r) _)]
      exact measuredPower_le_small_exp _ _ _ hε (h₁ r))
  have h := (common_effective_higher_moments_order S hr hs c n hc hn).1
  change (∫⁻ r, ENNReal.ofReal ((ν r)^n) ∂μ) < ∫⁻ r, ENNReal.ofReal ((p r)^n) ∂μ at h
  rw [← ofReal_integral_eq_lintegral_ofReal hPI (Eventually.of_forall (fun r => pow_nonneg (h₀ r) _)),
    ← ofReal_integral_eq_lintegral_ofReal hNI (Eventually.of_forall (fun r => pow_nonneg (h₁ r) _))] at h
  have h' : (∫ r, (ν r)^n ∂μ) < ∫ r, (p r)^n ∂μ :=
    lt_of_not_ge (fun H => (not_le_of_gt h) (ENNReal.ofReal_le_ofReal H))
  have hn' : 0 < (↑((n)!):ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact div_lt_div_of_pos_right h' hn'

#print axioms actual_midpoint_positive_coefficient_order
#print axioms measuredCommon_exp_integrable
#print axioms actual_pair_nu_series_at_same_gap
end SAQG.Full.Dynamics
