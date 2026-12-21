import Dynamics.OrderJumpExponentialTail
import Dynamics.OrderTimeChart

/-! Finite positive-power moments and their strict ordering for the
actual same two measured clocks. The positive exponential
dominator is constructed from the very same finite guide rates,
not inferred from a finite-z strict inequality. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped ENNReal Nat
namespace SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def measuredResolvedMomentKernel (n : ℕ) (q : ℝ×ℝ) : ℝ :=
  (harmonicProperTime q.1 q.2)^n/(q.1+q.2)

def measuredComplianceMomentKernel (t u : ℝ) (n : ℕ) (q : ℝ×ℝ) : ℝ :=
  (harmonicProperTime t u)^n/(q.1+q.2)

theorem measuredPower_le_small_exp (n : ℕ) (ε X : ℝ) (he : 0 < ε) (hx : 0 ≤ X) :
    X^n ≤ ((↑((n)!):ℝ)/ε^n)*Real.exp (ε*X) := by
  have h := Real.pow_div_factorial_le_exp (ε*X) (mul_nonneg he.le hx) n
  have hf : 0 < (↑((n)!):ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hp : 0 < ε^n := pow_pos he n
  have HH := (div_le_iff₀ hf).1 h
  rw [mul_pow] at HH
  calc
    _ ≤ (Real.exp (ε*X)*(↑((n)!):ℝ))/ε^n := (le_div_iff₀ hp).2 (by simpa only [mul_comm] using HH)
    _ = _ := by ring

theorem harmonicProperTime_le_total (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    harmonicProperTime s t ≤ s+t := by
  unfold harmonicProperTime
  apply (div_le_iff₀ (add_pos hs ht)).2
  nlinarith [sq_nonneg s,sq_nonneg t,mul_nonneg hs.le ht.le]

theorem actualMeasuredTime_sum_exponential (S : SpectralPort ι) (hR : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (t u ε : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hε : ∀ i, 0 < (measuredJumpRates S hR hs).scale i-ε) :
    actualTwoLegExpectation S hR hs t u (fun q => ENNReal.ofReal (Real.exp (ε*(q.1+q.2)))) =
      ENNReal.ofReal (Real.exp ((t+u)*(measuredJumpRates S hR hs).positiveExponent ε)) := by
  let Q := measuredJumpRates S hR hs
  let f := fun x : ℝ => ENNReal.ofReal (Real.exp (ε*x))
  have hM : Measurable f := by unfold f; fun_prop
  have hG (q : ℝ×ℝ) : ENNReal.ofReal (Real.exp (ε*(q.1+q.2))) = f q.1*f q.2 := by
    unfold f
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,mul_add]
  unfold actualTwoLegExpectation
  simp_rw [hG]
  change (∫⁻ q, f q.1*f q.2 ∂((Q.timeLaw t).prod (Q.timeLaw u))) = _
  calc
    _ = (∫⁻ x, f x ∂Q.timeLaw t)*(∫⁻ y, f y ∂Q.timeLaw u) :=
      lintegral_prod_mul hM.aemeasurable hM.aemeasurable
    _ = _ := by
      unfold f
      rw [Q.timeLaw_exponentialMoment t ε ht hε,Q.timeLaw_exponentialMoment u ε hu hε,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,add_mul]

theorem actualMeasuredTime_order_support (S : SpectralPort ι) (hR : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (t u : ℝ) :
    ∀ᵐ q ∂((measuredTimeLaw S hR hs t).prod (measuredTimeLaw S hR hs u)), t ≤ q.1 ∧ u ≤ q.2 := by
  have hP : MeasurableSet ((Ici t).prod (Ici u)) := measurableSet_Ici.prod measurableSet_Ici
  refine (Measure.ae_prod_iff_ae_ae hP).2 ?_
  filter_upwards [(measuredJumpRates S hR hs).timeLaw_lower t] with q hq
  exact ((measuredJumpRates S hR hs).timeLaw_lower u).mono (fun _ hv => ⟨hq,hv⟩)

theorem measuredConditional_moment_integrability (S : SpectralPort ι)
    (hR : (schurGuideR S).PosDef) (hs : baseVisibleSpread S) (t u ε : ℝ) (n : ℕ)
    (ht : 0 < t) (hu : 0 < u) (hε : 0 < ε)
    (hRε : ∀ i, 0 < (measuredJumpRates S hR hs).scale i-ε) :
    let μ := (measuredTimeLaw S hR hs t).prod (measuredTimeLaw S hR hs u)
    Integrable (measuredResolvedMomentKernel n) μ ∧ Integrable (measuredComplianceMomentKernel t u n) μ := by
  intro μ
  let G := fun q : ℝ×ℝ => Real.exp (ε*(q.1+q.2))
  let C := ((↑((n)!):ℝ)/ε^n)/(t+u)
  have hC : 0 ≤ C := by unfold C; positivity
  have hGm : Measurable (fun q => ENNReal.ofReal (G q)) := by unfold G; fun_prop
  have hI : Integrable G μ := by
    have h := actualMeasuredTime_sum_exponential S hR hs t u ε ht.le hu.le hRε
    change (∫⁻ q, ENNReal.ofReal (G q) ∂μ)=_ at h
    have hT : (∫⁻ q, ENNReal.ofReal (G q) ∂μ) ≠ ∞ := h.trans_ne ENNReal.ofReal_ne_top
    have hi := integrable_toReal_of_lintegral_ne_top hGm.aemeasurable hT
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _),G] using hi
  have hBounds (q : ℝ×ℝ) (hqt : t ≤ q.1) (hqu : u ≤ q.2) :
      0 ≤ measuredComplianceMomentKernel t u n q ∧
      measuredComplianceMomentKernel t u n q ≤ measuredResolvedMomentKernel n q ∧
      measuredResolvedMomentKernel n q ≤ C*G q := by
    have hq1 := ht.trans_le hqt
    have hq2 := hu.trans_le hqu
    have hsum := add_pos hq1 hq2
    have hs₀ := harmonicProperTime_pos _ _ ht hu
    have hE  := measuredPower_le_small_exp n ε (q.1+q.2) hε hsum.le
    have hH := harmonicProperTime_le_total _ _ hq1 hq2
    have hP : 0 ≤ (harmonicProperTime q.1 q.2)^n :=
      pow_nonneg (harmonicProperTime_pos _ _ hq1 hq2).le _
    unfold measuredComplianceMomentKernel measuredResolvedMomentKernel
    refine ⟨div_nonneg (pow_nonneg hs₀.le _) hsum.le,
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hs₀.le
        (harmonicProperTime_mono _ _ _ _ ht hu hqt hqu) _) hsum.le,?_⟩
    calc
      _ ≤ (harmonicProperTime q.1 q.2)^n/(t+u) :=
        div_le_div_of_nonneg_left hP (add_pos ht hu) (add_le_add hqt hqu)
      _ ≤ (((↑((n)!):ℝ)/ε^n)*G q)/(t+u) :=
        div_le_div_of_nonneg_right ((pow_le_pow_left₀ (harmonicProperTime_pos _ _ hq1 hq2).le hH n).trans hE) (add_pos ht hu).le
      _ = _ := by unfold C; ring
  have hDom := hI.const_mul C
  constructor
  · have hM : Measurable (measuredResolvedMomentKernel n) := by
      unfold measuredResolvedMomentKernel harmonicProperTime
      fun_prop
    refine hDom.mono' hM.aestronglyMeasurable ?_
    filter_upwards [actualMeasuredTime_order_support S hR hs t u] with q hq
    have b := hBounds q hq.1 hq.2
    rw [Real.norm_of_nonneg (b.1.trans b.2.1)]
    exact b.2.2
  · have hM : Measurable (measuredComplianceMomentKernel t u n) := by
      unfold measuredComplianceMomentKernel harmonicProperTime
      fun_prop
    refine hDom.mono' hM.aestronglyMeasurable ?_
    filter_upwards [actualMeasuredTime_order_support S hR hs t u] with q hq
    have b := hBounds q hq.1 hq.2
    rw [Real.norm_of_nonneg b.1]
    exact b.2.1.trans b.2.2

theorem actualMeasuredConditional_moment_order (S : SpectralPort ι)
    (hR : (schurGuideR S).PosDef) (hs : baseVisibleSpread S) (t u : ℝ) (n : ℕ)
    (ht : 0 < t) (hu : 0 < u) (hn : n ≠ 0) :
    let μ := (measuredTimeLaw S hR hs t).prod (measuredTimeLaw S hR hs u)
    (∫ q, measuredComplianceMomentKernel t u n q ∂μ) <
      ∫ q, measuredResolvedMomentKernel n q ∂μ := by
  intro μ
  let Q := measuredJumpRates S hR hs
  obtain ⟨ε,hε,hεR,_⟩ := Q.small_exponentialMoment 1 zero_lt_one
  obtain ⟨hI,hJ⟩ := measuredConditional_moment_integrability S hR hs t u ε n ht hu hε hεR
  exact positiveSubordination_moment_strict _ _ _ _ n ht hu hn
    (Q.timeLaw_lower t) (Q.timeLaw_lower u) (Q.timeLaw_positive_jump t ht) hI hJ

#print axioms actualMeasuredTime_sum_exponential
#print axioms measuredConditional_moment_integrability
#print axioms actualMeasuredConditional_moment_order
end SAQG.Full.Dynamics
