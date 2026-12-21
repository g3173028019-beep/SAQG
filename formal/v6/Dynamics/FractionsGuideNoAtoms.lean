import Dynamics.FractionsGuideSupport

/-! After separating the actual §6 atom, there are no further atoms:
the inverse-slope readout is continuous above the bottom. The literal
monotone design change preserves this fact on its strictly positive
domain. Thus a nontrivial measured residual admits every finite
orthogonal polynomial rank; it has not been replaced by an assumed
finitely supported fitting law. -/
namespace SAQG.Full.Dynamics.Fractions
open Set Filter MeasureTheory SAQG.Full.Dynamics
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 1050000

theorem guideCDF_continuousAt_above (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j∈P.levels,δ≤j.mass^2) (y : ℝ) (hy : guideF P 0<y) :
    ContinuousAt (guideCDF P δ hδ hg) y := by
  let y₀ := guideF P 0
  let E := GuideOrderIso P δ hδ hg
  let L := fun z : ℝ => E.symm (⟨max z y₀,le_max_right z y₀⟩ : Ici y₀)
  let S := fun x : Ici (0:ℝ) => guideMom P x 2/(guideMom P x 1)^2
  let f := fun z : ℝ => (S (L z))⁻¹
  have hS : Continuous S := by
    change Continuous (Set.domRestrict (Ici (0:ℝ))
      (fun x => guideMom P x 2/(guideMom P x 1)^2))
    apply continuousOn_iff_continuous_domRestrict.1
    exact fun x hx => (derivative_guide_f_slope P x δ hx hδ hg).continuousAt.continuousWithinAt
  have hMap : Continuous (fun z : ℝ => (⟨max z y₀,le_max_right z y₀⟩ : Ici y₀)) :=
    (continuous_id.max continuous_const).subtype_mk _
  have hL : Continuous L := E.symm.continuous.comp hMap
  have hNZ (x : Ici (0:ℝ)) : S x≠0 :=
    (zero_lt_one.trans_le (guide_derivative_signs P x δ x.property hδ hg).1).ne'
  have hF : Continuous f := (hS.comp hL).inv₀ (fun z => hNZ (L z))
  apply hF.continuousAt.congr
  filter_upwards [Ioi_mem_nhds hy] with z hz
  have he : guideF P (L z).val=z := by
    have H := congrArg Subtype.val (E.apply_symm_apply (⟨max z y₀,le_max_right z y₀⟩ : Ici y₀))
    change guideF P (L z).val=max z y₀ at H
    have hz' : y₀≤z := (show y₀<z from hz).le
    exact H.trans (max_eq_left hz')
  have hEval := guideCDF_eval P δ (L z).val hδ hg (L z).property
  rw [he] at hEval
  exact hEval.symm

theorem guide_residual_no_atoms (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j∈P.levels,δ≤j.mass^2) :
    NullSingletonClass (guideResidual P δ hδ hg) := by
  let ν := (guideCDF P δ hδ hg).measure
  let y₀ := guideF P 0
  let R := ν.restrict (Ioi y₀)
  constructor
  intro y
  change ((R univ)⁻¹ • R) {y}=0
  unfold R
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply (measurableSet_singleton y)]
  by_cases hy : y₀<y
  · have he : ({y}:Set ℝ)∩Ioi y₀={y} := inter_eq_left.mpr (singleton_subset_iff.mpr hy)
    have hc := (guideCDF_continuousAt_above P δ hδ hg y hy).continuousWithinAt (s:=Iio y)
    have hv : ν {y}=0 := by
      unfold ν
      rw [StieltjesFunction.measure_singleton,leftLim_eq_of_tendsto hc,sub_self,ENNReal.ofReal_zero]
    rw [he,hv,mul_zero]
  · have he : ({y}:Set ℝ)∩Ioi y₀=∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨z,hz⟩
      have e : z=y := mem_singleton_iff.mp hz.1
      subst z
      exact hy hz.2
    rw [he,measure_empty,mul_zero]

theorem guide_transformed_residual_no_atoms (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j∈P.levels,δ≤j.mass^2) (cStar : ℝ) (hD : 0<guideF P 0+cStar) :
    NullSingletonClass (guideTransformedResidual P δ hδ hg cStar) := by
  let y₀ := guideF P 0
  let D := y₀+cStar
  let ν := (guideCDF P δ hδ hg).measure
  let R := ν.restrict (Ioi y₀)
  let μ := guideResidual P δ hδ hg
  let T := fun y : ℝ => D/(y+cStar)
  have hT : Measurable T := measurable_const.div (measurable_id.add_const _)
  have hInj : InjOn T (Ioi y₀) := by
    intro x hx y hy h
    have hx' : 0<x+cStar := by linarith only [hD,mem_Ioi.mp hx]
    have hy' : 0<y+cStar := by linarith only [hD,mem_Ioi.mp hy]
    have hh : D/(x+cStar)=D/(y+cStar) := h
    have q := (div_eq_div_iff hx'.ne' hy'.ne').mp hh
    exact (add_right_cancel (mul_left_cancel₀ hD.ne' q)).symm
  constructor
  intro t
  change (μ.map T) {t}=0
  rw [Measure.map_apply hT (measurableSet_singleton _)]
  change ((R univ)⁻¹ • R) (T ⁻¹' {t})=0
  unfold R
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply (hT (measurableSet_singleton t))]
  suffices ν ((T ⁻¹' {t})∩Ioi y₀)=0 by rw [this,mul_zero]
  by_cases h : ((T ⁻¹' {t})∩Ioi y₀).Nonempty
  · obtain ⟨q,hq⟩ := h
    have he : ((T ⁻¹' {t})∩Ioi y₀)={q} := by
      ext z
      constructor
      · intro hz
        exact mem_singleton_iff.mpr (hInj hz.2 hq.2
          ((mem_singleton_iff.mp hz.1).trans (mem_singleton_iff.mp hq.1).symm))
      · rintro rfl; exact hq
    suffices hz : R {q}=0 by
      unfold R at hz
      rw [Measure.restrict_apply (measurableSet_singleton q),
        inter_eq_left.mpr (singleton_subset_iff.mpr hq.2)] at hz
      rw [he,hz]
    -- The same direct CDF singleton calculation, before scaling.
    unfold R
    rw [Measure.restrict_apply (measurableSet_singleton q),
      inter_eq_left.mpr (singleton_subset_iff.mpr hq.2)]
    have ht := (guideCDF_continuousAt_above P δ hδ hg q hq.2).continuousWithinAt (s:=Iio q)
    unfold ν
    rw [StieltjesFunction.measure_singleton,leftLim_eq_of_tendsto ht,sub_self,ENNReal.ofReal_zero]
  · rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty]

#print axioms guideCDF_continuousAt_above
#print axioms guide_residual_no_atoms
#print axioms guide_transformed_residual_no_atoms
end
end SAQG.Full.Dynamics.Fractions
