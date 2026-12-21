import Dynamics.RingPressure
import Mathlib.MeasureTheory.Integral.Prod

/-! The conditional positive subordination comparison in ord:order.
On the common resolved-time laws, the actual pair has the harmonic
effective time of the resolved two propagators, while the compliance
comparison uses the original two clocks. The distribution construction
and its identification with the reciprocal port law are separate. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SAQG.Full.Dynamics

def harmonicProperTime (a b : ℝ) : ℝ := a*b/(a+b)

theorem harmonicProperTime_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 < harmonicProperTime a b := div_pos (mul_pos ha hb) (add_pos ha hb)

theorem harmonicProperTime_symm (a b : ℝ) : harmonicProperTime a b=harmonicProperTime b a := by
  unfold harmonicProperTime
  rw [mul_comm,add_comm]

theorem harmonicProperTime_left_strict (a b A : ℝ) (ha : 0 < a) (hb : 0 < b) (hA : a < A) :
    harmonicProperTime a b < harmonicProperTime A b := by
  unfold harmonicProperTime
  apply (div_lt_div_iff₀ (add_pos ha hb) (add_pos (ha.trans hA) hb)).2
  have H := mul_pos (sub_pos.2 hA) (pow_pos hb 2)
  linarith only [H,show A*b*(a+b)-a*b*(A+b)=(A-a)*b^2 by ring]

theorem harmonicProperTime_mono (a b A B : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hA : a ≤ A) (hB : b ≤ B) :
    harmonicProperTime a b ≤ harmonicProperTime A B := by
  have h₁ : harmonicProperTime a b ≤ harmonicProperTime A b := by
    rcases lt_or_eq_of_le hA with h | h
    · exact (harmonicProperTime_left_strict a b A ha hb h).le
    · rw [h]
  have h₂ : harmonicProperTime A b ≤ harmonicProperTime A B := by
    rw [harmonicProperTime_symm A b,harmonicProperTime_symm A B]
    rcases lt_or_eq_of_le hB with h | h
    · exact (harmonicProperTime_left_strict b A B hb (ha.trans_le hA) h).le
    · rw [h]
  exact h₁.trans h₂

theorem harmonicProperTime_strict_resolved (a b A B : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hA : a < A) (hB : b ≤ B) :
    harmonicProperTime a b < harmonicProperTime A B :=
  (harmonicProperTime_left_strict a b A ha hb hA).trans_le
    (harmonicProperTime_mono A b A B (ha.trans hA) hb le_rfl hB)

def resolvedPairDamping (z : ℝ) (q : ℝ×ℝ) : ℝ :=
  Real.exp (-z*harmonicProperTime q.1 q.2)/(q.1+q.2)

def compliancePairDamping (a b z : ℝ) (q : ℝ×ℝ) : ℝ :=
  Real.exp (-z*harmonicProperTime a b)/(q.1+q.2)

private theorem resolvedDamping_integrable (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a b z : ℝ) (ha : 0 < a) (hb : 0 < b) (hz : 0 ≤ z)
    (hμ : ∀ᵐ s ∂μ, a ≤ s) (hν : ∀ᵐ s ∂ν, b ≤ s) :
    Integrable (resolvedPairDamping z) (μ.prod ν) ∧
      Integrable (compliancePairDamping a b z) (μ.prod ν) := by
  have hP : ∀ᵐ q ∂(μ.prod ν), a ≤ q.1 ∧ b ≤ q.2 := by
    refine (Measure.ae_prod_iff_ae_ae
      ((measurableSet_Ici : MeasurableSet (Ici a)).prod measurableSet_Ici)).2 ?_
    filter_upwards [hμ] with u hu
    exact hν.mono (fun v hv => ⟨hu,hv⟩)
  have hI : Integrable (fun _ : ℝ×ℝ => (a+b)⁻¹) (μ.prod ν) := integrable_const _
  have hfirst : Measurable (resolvedPairDamping z) := by unfold resolvedPairDamping harmonicProperTime; fun_prop
  have hsecond : Measurable (compliancePairDamping a b z) := by unfold compliancePairDamping; fun_prop
  constructor
  · apply hI.mono' hfirst.aestronglyMeasurable
    filter_upwards [hP] with q hq
    have hS := add_pos (ha.trans_le hq.1) (hb.trans_le hq.2)
    unfold resolvedPairDamping
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hS.le)]
    have hE : Real.exp (-z*harmonicProperTime q.1 q.2) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hz)
        (harmonicProperTime_pos _ _ (ha.trans_le hq.1) (hb.trans_le hq.2)).le)
    exact (div_le_div_of_nonneg_right hE hS.le).trans
      (by simpa only [one_div] using inv_anti₀ (add_pos ha hb) (add_le_add hq.1 hq.2))
  · apply hI.mono' hsecond.aestronglyMeasurable
    filter_upwards [hP] with q hq
    have hS := add_pos (ha.trans_le hq.1) (hb.trans_le hq.2)
    unfold compliancePairDamping
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hS.le)]
    have hE : Real.exp (-z*harmonicProperTime a b) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hz)
        (harmonicProperTime_pos _ _ ha hb).le)
    exact (div_le_div_of_nonneg_right hE hS.le).trans
      (by simpa only [one_div] using inv_anti₀ (add_pos ha hb) (add_le_add hq.1 hq.2))

/-- Strict inequality for the precise common conditional measure
factor 1/(s+s′). A nonzero real jump on one leg is sufficient; a
fitted signed density or independent retuning cannot replace it. -/
theorem positiveSubordination_conditional_strict (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a b z : ℝ) (ha : 0 < a) (hb : 0 < b) (hz : 0 < z)
    (hμ : ∀ᵐ s ∂μ, a ≤ s) (hν : ∀ᵐ s ∂ν, b ≤ s)
    (hJump : 0 < μ (Ioi a)) :
    (∫ q, resolvedPairDamping z q ∂(μ.prod ν)) <
      (∫ q, compliancePairDamping a b z q ∂(μ.prod ν)) := by
  let f := resolvedPairDamping z
  let g := compliancePairDamping a b z
  let F := fun q => g q-f q
  obtain ⟨hf,hg⟩ := resolvedDamping_integrable μ ν a b z ha hb hz.le hμ hν
  have hP : ∀ᵐ q ∂(μ.prod ν), a ≤ q.1 ∧ b ≤ q.2 := by
    refine (Measure.ae_prod_iff_ae_ae
      ((measurableSet_Ici : MeasurableSet (Ici a)).prod measurableSet_Ici)).2 ?_
    filter_upwards [hμ] with u hu
    exact hν.mono (fun v hv => ⟨hu,hv⟩)
  have hF : Integrable F (μ.prod ν) := hg.sub hf
  have h0 : 0 ≤ᵐ[μ.prod ν] F := by
    filter_upwards [hP] with q hq
    unfold F f g compliancePairDamping resolvedPairDamping
    apply sub_nonneg.2
    apply div_le_div_of_nonneg_right _ (add_nonneg (ha.trans_le hq.1).le (hb.trans_le hq.2).le)
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonpos_left (harmonicProperTime_mono _ _ _ _ ha hb hq.1 hq.2) (neg_nonpos.2 hz.le)
  have hr : Ioi a ×ˢ Ici b ⊆ Function.support F := by
    intro q hq
    have hA : a < q.1 := hq.1
    have hB : b ≤ q.2 := hq.2
    apply ne_of_gt
    change 0 < g q-f q
    unfold f g compliancePairDamping resolvedPairDamping
    apply sub_pos.2
    apply div_lt_div_of_pos_right _ (add_pos (ha.trans hA) (hb.trans_le hB))
    apply Real.exp_lt_exp.2
    exact mul_lt_mul_of_neg_left (harmonicProperTime_strict_resolved _ _ _ _ ha hb hA hB) (neg_lt_zero.2 hz)
  have hFull : ν (Ici b) = 1 := by
    have H : Ici b =ᵐ[ν] (univ : Set ℝ) := by
      filter_upwards [hν] with q hq
      simp [hq]
    rw [measure_congr H,measure_univ]
  have hRect : 0 < (μ.prod ν) (Ioi a ×ˢ Ici b) := by
    rw [Measure.prod_prod,hFull,mul_one]
    exact hJump
  have h := (integral_pos_iff_support_of_nonneg_ae h0 hF).2 (hRect.trans_le (measure_mono hr))
  change 0 < (∫ q, g q-f q ∂(μ.prod ν)) at h
  rw [integral_sub hg hf] at h
  exact sub_pos.1 h

/-- The comparison of positive effective-time moments uses the same
common conditional measure; the orientation is opposite to damping. -/
theorem positiveSubordination_moment_strict (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a b : ℝ) (n : ℕ) (ha : 0 < a) (hb : 0 < b) (hn : n ≠ 0)
    (hμ : ∀ᵐ s ∂μ, a ≤ s) (hν : ∀ᵐ s ∂ν, b ≤ s) (hJump : 0 < μ (Ioi a))
    (hI : Integrable (fun q : ℝ×ℝ => (harmonicProperTime q.1 q.2)^n/(q.1+q.2)) (μ.prod ν))
    (hJ : Integrable (fun q : ℝ×ℝ => (harmonicProperTime a b)^n/(q.1+q.2)) (μ.prod ν)) :
    (∫ q, (harmonicProperTime a b)^n/(q.1+q.2) ∂(μ.prod ν)) <
      (∫ q, (harmonicProperTime q.1 q.2)^n/(q.1+q.2) ∂(μ.prod ν)) := by
  let f := fun q : ℝ×ℝ => (harmonicProperTime q.1 q.2)^n/(q.1+q.2)
  let g := fun q : ℝ×ℝ => (harmonicProperTime a b)^n/(q.1+q.2)
  let F := fun q => f q-g q
  have hP : ∀ᵐ q ∂(μ.prod ν), a ≤ q.1 ∧ b ≤ q.2 := by
    refine (Measure.ae_prod_iff_ae_ae
      ((measurableSet_Ici : MeasurableSet (Ici a)).prod measurableSet_Ici)).2 ?_
    filter_upwards [hμ] with u hu
    exact hν.mono (fun v hv => ⟨hu,hv⟩)
  have h0 : 0 ≤ᵐ[μ.prod ν] F := by
    filter_upwards [hP] with q hq
    unfold F f g
    exact sub_nonneg.2 (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (harmonicProperTime_pos _ _ ha hb).le
        (harmonicProperTime_mono _ _ _ _ ha hb hq.1 hq.2) n)
      (add_nonneg (ha.trans_le hq.1).le (hb.trans_le hq.2).le))
  have hR : Ioi a ×ˢ Ici b ⊆ Function.support F := by
    intro q hq
    have hA : a < q.1 := hq.1
    have hB : b ≤ q.2 := hq.2
    apply ne_of_gt
    change 0 < f q-g q
    unfold f g
    exact sub_pos.2 (div_lt_div_of_pos_right
      (pow_lt_pow_left₀ (harmonicProperTime_strict_resolved _ _ _ _ ha hb hA hB)
        (harmonicProperTime_pos _ _ ha hb).le hn)
      (add_pos (ha.trans hA) (hb.trans_le hB)))
  have hFull : ν (Ici b) = 1 := by
    have H : Ici b =ᵐ[ν] (univ : Set ℝ) := by
      filter_upwards [hν] with q hq
      simp [hq]
    rw [measure_congr H,measure_univ]
  have hRect : 0 < (μ.prod ν) (Ioi a ×ˢ Ici b) := by
    rw [Measure.prod_prod,hFull,mul_one]
    exact hJump
  have h := (integral_pos_iff_support_of_nonneg_ae h0 (hI.sub hJ)).2
    (hRect.trans_le (measure_mono hR))
  change 0 < (∫ q, f q-g q ∂(μ.prod ν)) at h
  rw [integral_sub hI hJ] at h
  exact sub_pos.1 h

#print axioms harmonicProperTime_strict_resolved
#print axioms positiveSubordination_conditional_strict
#print axioms positiveSubordination_moment_strict
end SAQG.Full.Dynamics
