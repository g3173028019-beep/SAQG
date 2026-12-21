import Dynamics.ComplianceMomentOrder
import Dynamics.CompliancePhysicalRightmost

/-! §20: every strictly positive inverse-moment order in actual
measured compliance exceeds the correctly matched rigid response. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace SAQG.Full.Dynamics.ComplianceCone

private theorem higher_mean_strict
    {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (μ : Measure α) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (C : α → ℝ) (hC : Measurable C) (hC₀ : ∀ᵐ q ∂μ, 0 ≤ C q)
    (gap : Ω → ℝ) (r : ℝ) (hr : 0 < r) (j : ℕ)
    (hgap : ∀ᵐ q ∂ν, 0 < gap q) (hspread : ν {q | gap q ≠ r} ≠ 0)
    (hI : Integrable (fun q => moment μ C (gap q) 1) ν)
    (hJ : Integrable (fun q => moment μ C (gap q) (j+2)) ν)
    (hm : (∫ q, moment μ C (gap q) 1 ∂ν) = moment μ C r 1) :
    moment μ C r (j+2) < ∫ q, moment μ C (gap q) (j+2) ∂ν := by
  let F := fun t => moment μ C t 1
  let G := fun t => moment μ C t (j+2)
  let k := ((j+2:ℕ):ℝ) * (moment μ C r (j+3)/moment μ C r 2)
  let Q := fun q => G (gap q)-G r - k*(F (gap q)-F r)
  have hT : ∀ᵐ q ∂ν, 0 ≤ Q q ∧ (Q q≠0 ↔ gap q≠r) := by
    filter_upwards [hgap] with q hq
    by_cases e : gap q=r
    · simp [Q,e]
    · have hp : 0 < Q q := higherTangent_strict_pos μ C hC hC₀ hμ (gap q) r hq hr e j
      exact ⟨hp.le,iff_of_true hp.ne' e⟩
  have hS : Function.support Q =ᵐ[ν] {q | gap q≠r} := hT.mono (fun _ h => h.2)
  have hL : Integrable (fun q => F (gap q)-F r) ν := hI.sub (integrable_const _)
  have hR : Integrable (fun q => G (gap q)-G r) ν := hJ.sub (integrable_const _)
  have hQ : Integrable Q ν := hR.sub (hL.const_mul _)
  have Hp : 0 < ∫ q, Q q ∂ν := by
    rw [integral_pos_iff_support_of_nonneg_ae (hT.mono (fun _ h => h.1)) hQ,measure_congr hS]
    exact pos_iff_ne_zero.2 hspread
  have hv : ν.real univ=1 := by simp [Measure.real_def]
  have hCancel : ∫ q, k*(F (gap q)-F r) ∂ν = 0 := by
    rw [integral_const_mul,integral_sub hI (integrable_const _),
      integral_const,hv,one_smul,show (∫ q, F (gap q) ∂ν)=F r from hm,sub_self,mul_zero]
  unfold Q at Hp
  rw [integral_sub hR (hL.const_mul _),integral_sub hJ (integrable_const _),
    integral_const,hv,one_smul,hCancel,sub_zero] at Hp
  exact sub_pos.1 Hp

def rectangleHigher (a b x : ℝ) (j : ℕ) : ℝ :=
  moment (exposureMeasure a b) (fun q : ℝ×ℝ => q.1+q.2) x (j+2)

private theorem rect_measure_nonzero (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    exposureMeasure a b ≠ 0 := by
  apply Measure.measure_univ_pos.mp
  unfold exposureMeasure
  rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,
    Measure.restrict_apply_univ,Real.volume_Ioc,Real.volume_Ioc,sub_zero,sub_zero,
    pos_iff_ne_zero,ne_eq,mul_eq_zero]
  exact not_or.mpr ⟨(ENNReal.ofReal_pos.mpr ha).ne', (ENNReal.ofReal_pos.mpr hb).ne'⟩

theorem actual_rectangle_higher_moment_strict
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (gap : Ω → ℝ) (r a b : ℝ) (ha : 0<a) (hb : 0<b) (hr : 0<r) (j : ℕ)
    (hgap : ∀ᵐ q ∂ν, 0<gap q) (hspread : ν {q | gap q≠r} ≠ 0)
    (hI : Integrable (fun q => rectangleCompliance a b (gap q)) ν)
    (hJ : Integrable (fun q => rectangleHigher a b (gap q) j) ν)
    (hm : (∫ q, rectangleCompliance a b (gap q) ∂ν)=rectangleCompliance a b r) :
    rectangleHigher a b r j < ∫ q, rectangleHigher a b (gap q) j ∂ν := by
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  have hC : Measurable (fun q : ℝ×ℝ => q.1+q.2) := by fun_prop
  have hC₀ : ∀ᵐ q ∂exposureMeasure a b, 0 ≤ q.1+q.2 := by
    filter_upwards [exposure_support_inner a b] with q hq
    linarith [hq.1.1,hq.2.1]
  exact higher_mean_strict (exposureMeasure a b) (rect_measure_nonzero a b ha hb) ν
    (fun q : ℝ×ℝ => q.1+q.2) hC hC₀ gap r hr j hgap hspread hI hJ hm

#print axioms actual_rectangle_higher_moment_strict
end SAQG.Full.Dynamics.ComplianceCone
