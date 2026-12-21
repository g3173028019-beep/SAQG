import Dynamics.ComplianceRigid
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! §20: the rigid squared gap selected by the mean compliance exists
uniquely above the genuine lower gap, before measuring a shear. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace SAQG.Full.Dynamics.ComplianceCone

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (C : α → ℝ) (hC : Measurable C) (hC₀ : ∀ᵐ q ∂μ, 0 ≤ C q)

include hC hC₀ in
theorem static_compliance_strictAnti (hμ : μ ≠ 0) :
    StrictAntiOn (fun t => moment μ C t 1) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · intro t ht
    exact (moment_hasDeriv μ C hC hC₀ t ht 0).continuousAt.continuousWithinAt
  · intro t ht
    have hp : 0 < t := interior_subset ht
    rw [(moment_hasDeriv μ C hC hC₀ t hp 0).deriv]
    simpa only [zero_add,Nat.cast_one,neg_mul,one_mul] using
      neg_lt_zero.mpr (moment_pos μ C hC hC₀ hμ t hp 2)

include hC hC₀ in
theorem static_compliance_atTop :
    Tendsto (fun t => moment μ C t 1) atTop (𝓝 0) := by
  have H := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (F := fun t q => (t+C q)⁻¹) (l := atTop) (f := fun _ => (0:ℝ))
    (fun _ => (1:ℝ))
  refine ?_
  have h := H (Eventually.of_forall fun t =>
    (show Measurable (fun q => (t+C q)⁻¹) by fun_prop).aestronglyMeasurable)
    ((eventually_ge_atTop (1:ℝ)).mono fun t ht => hC₀.mono fun q hq => by
      have Hp : 0 < t+C q := by linarith
      rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 Hp.le)]
      exact inv_le_one_of_one_le₀ (by linarith))
    (integrable_const _)
    (Eventually.of_forall fun q => tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (C q) tendsto_id))
  simpa [moment] using h

include hC hC₀ in
theorem unique_rigid_gap_above_floor {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hμ : μ ≠ 0)
    (gap : Ω → ℝ) (m : ℝ) (hm : 0 < m)
    (hge : ∀ᵐ q ∂ν, m ≤ gap q) (hspread : ν {q | gap q ≠ m} ≠ 0)
    (hI : Integrable (fun q => moment μ C (gap q) 1) ν) :
    ∃! r : ℝ, m < r ∧ moment μ C r 1 = ∫ q, moment μ C (gap q) 1 ∂ν := by
  let F := fun t => moment μ C t 1
  let J := ∫ q, F (gap q) ∂ν
  have hmP := moment_pos μ C hC hC₀ hμ m hm 1
  have hAnti := static_compliance_strictAnti μ C hC hC₀ hμ
  have hqP : ∀ᵐ q ∂ν, 0 < F (gap q) := hge.mono fun q hq =>
    moment_pos μ C hC hC₀ hμ (gap q) (hm.trans_le hq) 1
  have hSupp : Function.support (fun q => F (gap q)) =ᵐ[ν] univ :=
    hqP.mono fun _ h => iff_true_intro h.ne'
  have hJ : 0 < J := by
    unfold J
    rw [integral_pos_iff_support_of_nonneg_ae (hqP.mono (fun _ h => h.le)) hI,
      measure_congr hSupp,measure_univ]
    exact zero_lt_one
  have hPen : ∀ᵐ q ∂ν, 0 ≤ F m-F (gap q) ∧
      (F m-F (gap q) ≠ 0 ↔ gap q ≠ m) := by
    filter_upwards [hge] with q hq
    by_cases he : gap q = m
    · simp [he]
    · have hl : m < gap q := lt_of_le_of_ne hq (Ne.symm he)
      have H := sub_pos.2 (hAnti hm (hm.trans hl) hl)
      have H' : 0 < F m - F (gap q) := H
      exact ⟨H'.le,iff_of_true H'.ne' he⟩
  have hSP : Function.support (fun q => F m-F (gap q)) =ᵐ[ν] {q | gap q ≠ m} :=
    hPen.mono fun _ h => h.2
  have hLT : J < F m := by
    have H : 0 < ∫ q, F m-F (gap q) ∂ν := by
      rw [integral_pos_iff_support_of_nonneg_ae (hPen.mono (fun _ h => h.1))
        ((integrable_const _).sub hI),measure_congr hSP]
      exact pos_iff_ne_zero.2 hspread
    rw [integral_sub (integrable_const _) hI,integral_const] at H
    have hval : ν.real univ = 1 := by simp [Measure.real_def]
    rw [hval,one_smul] at H
    exact sub_pos.1 H
  have hT := ((eventually_ge_atTop (m+1)).and
    ((static_compliance_atTop μ C hC hC₀).eventually (gt_mem_nhds hJ))).exists
  obtain ⟨b,hb,hbJ⟩ := hT
  have hb₀ : m < b := by linarith
  have hCont : ContinuousOn F (Icc m b) := by
    intro t ht
    exact (moment_hasDeriv μ C hC hC₀ t (hm.trans_le ht.1) 0).continuousAt.continuousWithinAt
  obtain ⟨r,hr,hrJ⟩ := intermediate_value_Icc' hb₀.le hCont
    (show J ∈ Icc (F b) (F m) from ⟨hbJ.le,hLT.le⟩)
  have hr₀ : m < r := by
    rcases lt_or_eq_of_le hr.1 with h | h
    · exact h
    · exact False.elim (hLT.ne (hrJ.symm.trans (congrArg F h.symm)))
  refine ⟨r,⟨hr₀,hrJ⟩,?_⟩
  intro t ht
  exact hAnti.injOn (hm.trans ht.1) (hm.trans hr₀) (ht.2.trans hrJ.symm)

#print axioms unique_rigid_gap_above_floor
end SAQG.Full.Dynamics.ComplianceCone
