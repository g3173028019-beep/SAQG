import Dynamics.ComplianceTranslation

/-! Right-hand shifted response inequality at the same measured static
compliance (§20). The control gap is the chosen solution of the actual
mean matching equation, not fitted from a shear measurement. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace SAQG.Full.Dynamics.ComplianceCone

theorem shifted_mean_below_matched_rigid
    {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (μ : Measure α) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (C : α → ℝ) (hC : Measurable C) (hC₀ : ∀ᵐ q ∂μ, 0 ≤ C q)
    (gap : Ω → ℝ) (r v : ℝ) (hr : 0 < r) (hv : 0 < v)
    (hgap : ∀ᵐ q ∂ν, 0 < gap q)
    (hspread : ν {q | gap q ≠ r} ≠ 0)
    (hI : Integrable (fun q => moment μ C (gap q) 1) ν)
    (hJ : Integrable (fun q => moment μ C (gap q+v) 1) ν)
    (hmatch : (∫ q, moment μ C (gap q) 1 ∂ν) = moment μ C r 1) :
    (∫ q, moment μ C (gap q+v) 1 ∂ν) < moment μ C (r+v) 1 := by
  let F := fun x => moment μ C x 1
  let R := moment μ C (r+v) 2 / moment μ C r 2
  let penalty := fun q => F (r+v) + R*(F (gap q)-F r) - F (gap q+v)
  have hn : ∀ᵐ q ∂ν, 0 ≤ penalty q ∧ (penalty q ≠ 0 ↔ gap q ≠ r) := by
    filter_upwards [hgap] with q hq
    by_cases E : gap q = r
    · simp [penalty,E]
    · have Ho := translatedTangent_strict_neg μ C hC hC₀ hμ (gap q) r v hq hr hv E
      have Hp : 0 < penalty q := by unfold penalty F R; unfold translatedTangent at Ho; linarith
      exact ⟨Hp.le,by simp [Hp.ne',E]⟩
  have hCst : ∀ z : ℝ, ν.real univ • z = z := by
    intro z
    have h : ν.real univ = 1 := by simp [Measure.real_def]
    rw [h,one_smul]
  have hIP : Integrable (fun q => F (gap q)-F r) ν := hI.sub (integrable_const _)
  have hL : Integrable (fun q => F (r+v)+R*(F (gap q)-F r)) ν :=
    (integrable_const _).add (hIP.const_mul _)
  have hP : Integrable penalty ν := hL.sub hJ
  have hS : Function.support penalty =ᵐ[ν] {q | gap q ≠ r} := hn.mono (fun _ h => h.2)
  have hPos : 0 < ∫ q, penalty q ∂ν := by
    rw [integral_pos_iff_support_of_nonneg_ae (hn.mono (fun _ h => h.1)) hP,measure_congr hS]
    exact pos_iff_ne_zero.2 hspread
  have E : (∫ q, R*(F (gap q)-F r) ∂ν) = 0 := by
    rw [integral_const_mul, integral_sub hI (integrable_const _), integral_const, hCst]
    change R*((∫ q, moment μ C (gap q) 1 ∂ν)-moment μ C r 1) = 0
    rw [hmatch,sub_self,mul_zero]
  unfold penalty at hPos
  rw [integral_sub hL hJ,integral_add (integrable_const _) (hIP.const_mul _),
      integral_const,hCst,E,add_zero] at hPos
  exact sub_pos.1 hPos

section Rectangle
open SAQG.Full.Dynamics

private theorem rect_finite (a b : ℝ) : IsFiniteMeasure (exposureMeasure a b) := by
  unfold exposureMeasure
  infer_instance

private theorem rect_positive (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : exposureMeasure a b ≠ 0 := by
  apply Measure.measure_univ_pos.mp
  unfold exposureMeasure
  rw [← univ_prod_univ, Measure.prod_prod,Measure.restrict_apply_univ,
    Measure.restrict_apply_univ,Real.volume_Ioc,Real.volume_Ioc,sub_zero,sub_zero,
    pos_iff_ne_zero,ne_eq,mul_eq_zero]
  exact not_or.mpr ⟨(ENNReal.ofReal_pos.mpr ha).ne', (ENNReal.ofReal_pos.mpr hb).ne'⟩

/-- The physical two-load rectangle, at the same s as the gaps of
the rigid and moving comparison. -/
def rectangleCompliance (a b s : ℝ) : ℝ :=
  moment (exposureMeasure a b) (fun q => q.1+q.2) s 1

theorem actual_rectangle_shifted_compliance_at_same_strength
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (gap : Ω → ℝ) (r v : ℝ) (hr : 0 < r) (hv : 0 < v)
    (hgap : ∀ᵐ q ∂ν, 0 < gap q)
    (hspread : ν {q | gap q ≠ r} ≠ 0)
    (hI : Integrable (fun q => rectangleCompliance a b (gap q)) ν)
    (hJ : Integrable (fun q => rectangleCompliance a b (gap q+v)) ν)
    (hmatch : (∫ q, rectangleCompliance a b (gap q) ∂ν) = rectangleCompliance a b r) :
    (∫ q, rectangleCompliance a b (gap q+v) ∂ν) < rectangleCompliance a b (r+v) := by
  let _ := rect_finite a b
  have hC : Measurable (fun q : ℝ×ℝ => q.1+q.2) := by fun_prop
  have hC₀ : ∀ᵐ q ∂exposureMeasure a b, 0 ≤ q.1+q.2 := by
    filter_upwards [exposure_support_inner a b] with q hq
    linarith [hq.1.1,hq.2.1]
  exact shifted_mean_below_matched_rigid (exposureMeasure a b) (rect_positive a b ha hb)
    ν (fun q => q.1+q.2) hC hC₀ gap r v hr hv hgap hspread hI hJ hmatch

#print axioms actual_rectangle_shifted_compliance_at_same_strength
end Rectangle

end SAQG.Full.Dynamics.ComplianceCone
