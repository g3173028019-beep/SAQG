import Dynamics.LowestLoadedChart
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Regularize the source's ratio tau*q/h by an exact divided difference
of the scalar rank-one load chart. This removes the opening singularity
without taking a fitted smooth approximation. -/
namespace SAQG.Full.Dynamics.LowestLoadedRatio
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedChart
open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section
set_option maxHeartbeats 850000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def crossSlope (S : SpectralPort ι) (j : ι) (u v : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.erase j, S.w i/((baseGap S i-u)*(baseGap S i-v))

omit [Nonempty ι] in
private theorem regular_secant (S : SpectralPort ι) (j : ι) (u v : ℝ)
    (hu : ∀ i, i ≠ j → u ≠ baseGap S i)
    (hv : ∀ i, i ≠ j → v ≠ baseGap S i) :
    regularSum S j u-regularSum S j v = (u-v)*crossSlope S j u v := by
  unfold regularSum crossSlope
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := (Finset.mem_erase.mp hi).1
  have h₁ : baseGap S i-u ≠ 0 := sub_ne_zero.mpr (hu i hi').symm
  have h₂ : baseGap S i-v ≠ 0 := sub_ne_zero.mpr (hv i hi').symm
  field_simp [h₁,h₂]
  ring

def regularRatio (S : SpectralPort ι) (j : ι) (u v : ℝ) : ℝ :=
  (S.w j+(u-baseGap S j)*(v-baseGap S j)*crossSlope S j u v)/
      (chartDen S j u*chartDen S j v)*(chartSlope S j u)⁻¹

omit [Nonempty ι] in
/-- Pointwise exact rational identity for the old ratio at nonzero h. -/
theorem loadRatio_regular_eq (S : SpectralPort ι) (j : ι) (u v : ℝ)
    (hu : ∀ i, i ≠ j → u ≠ baseGap S i) (hv : ∀ i, i ≠ j → v ≠ baseGap S i)
    (h : u ≠ v) (hDu : chartDen S j u ≠ 0) (hDv : chartDen S j v ≠ 0) :
    ((loadChart S j u-loadChart S j v)/(u-v))*(chartSlope S j u)⁻¹ =
      regularRatio S j u v := by
  have hCross : (u-baseGap S j)*chartDen S j v -
      (v-baseGap S j)*chartDen S j u =
      (u-v)*(S.w j+(u-baseGap S j)*(v-baseGap S j)*crossSlope S j u v) := by
    calc
      _ = (u-v)*S.w j+(u-baseGap S j)*(v-baseGap S j)*(regularSum S j u-regularSum S j v) := by
        unfold chartDen
        ring
      _ = _ := by rw [regular_secant S j u v hu hv]; ring
  unfold loadChart regularRatio
  rw [div_sub_div _ _ hDu hDv,mul_comm (chartDen S j u) (v-baseGap S j),hCross]
  field_simp [sub_ne_zero.mpr h,hDu,hDv]

omit [Nonempty ι] in
theorem regularRatio_diag (S : SpectralPort ι) (j : ι) (t : ℝ)
    (hA : chartSlope S j t ≠ 0) :
    regularRatio S j t t = 1 := by
  have hh : crossSlope S j t t = regularSlope S j t := by
    unfold crossSlope regularSlope
    simp [pow_two]
  unfold regularRatio
  rw [hh]
  change (S.w j+(t-baseGap S j)*(t-baseGap S j)*regularSlope S j t)/
      (chartDen S j t*chartDen S j t)*(chartSlope S j t)⁻¹ = _
  rw [← pow_two,← pow_two]
  exact mul_inv_cancel₀ hA

omit [Nonempty ι] in
theorem regularRatio_measurable (S : SpectralPort ι) (j : ι) (v : ℝ) :
    Measurable (fun u => regularRatio S j u v) := by
  unfold regularRatio crossSlope chartSlope chartDen regularSum regularSlope
  fun_prop

private theorem chart_on_lowest_range (S : SpectralPort ι)
    (x d t : ℝ) (hx : 0 ≤ x) (hd : 0 ≤ d)
    (ht : t ∈ Icc (lowest S x) (lowest S (x+d))) :
    ∃ c ∈ Icc x (x+d), lowest S c = t := by
  have hC : ContinuousOn (lowest S) (Icc x (x+d)) :=
    (lowest_lip_domain S).continuousOn.mono (fun _ hy => hx.trans hy.1)
  exact intermediate_value_Icc (by linarith : x ≤ x+d) hC ht

private theorem low_chart_pos (S : SpectralPort ι) (B : BaseFirstTwo S)
    (c : ℝ) (hc : 0 ≤ c) (hv : ∀ j, 0 < S.w j)
    (hDist : Function.Injective (baseGap S)) :
    0 < chartDen S B.first (lowest S c) ∧
    0 < chartSlope S B.first (lowest S c) := by
  have hD : 0 < chartDen S B.first (lowest S c) := by
    rcases hc.eq_or_lt with h|h
    · subst c
      unfold chartDen
      rw [zero_load_first S B,sub_self,zero_mul,sub_zero]
      exact hv B.first
    · have ht := (lowest_in_first_gap S B c h hv hDist).1
      have hE := chart_inverts_actual S B c hc hv hDist
      unfold loadChart at hE
      by_contra! hNonpos
      exact not_lt_of_ge (hE ▸ div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.le) hNonpos) h
  have hs : 0 ≤ regularSlope S B.first (lowest S c) :=
    Finset.sum_nonneg fun i _ => div_nonneg (S.w_nonneg i) (sq_nonneg _)
  exact ⟨hD,div_pos (add_pos_of_pos_of_nonneg (hv B.first) (mul_nonneg (sq_nonneg _) hs))
    (sq_pos_of_pos hD)⟩

/-- The source's actual lowest contact-chart ratio is strictly positive
and Lipschitz over its full compact load range including the removable
opening point, under distinct visible bare levels. -/
theorem lowest_ratio_regular (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x d : ℝ) (hx : 0 ≤ x) (hd : 0 < d)
    (hv : ∀ j, 0 < S.w j) (hDist : Function.Injective (baseGap S)) :
    let v := lowest S x
    let R := fun h => regularRatio S B.first (v+h) v
    let H := lowest S (x+d)-v
    Measurable R ∧ R 0 = 1 ∧
      (∃ C : ℝ≥0, LipschitzOnWith C R (Icc (0:ℝ) H)) ∧
      ∃ η > 0, ∀ h ∈ Icc (0:ℝ) H, η ≤ R h := by
  intro v R H
  have hD (u : ℝ) (hu : u ∈ Icc v (lowest S (x+d))) :
      0 < chartDen S B.first u ∧ 0 < chartSlope S B.first u := by
    obtain ⟨c,hc,he⟩ := chart_on_lowest_range S x d u hx hd.le hu
    rw [← he]
    exact low_chart_pos S B c (hx.trans hc.1) hv hDist
  have hV : v ∈ Icc v (lowest S (x+d)) :=
    ⟨le_rfl,lowest_monotone S hx (by linarith)⟩
  have hH : 0 ≤ H := sub_nonneg.mpr hV.2
  have hMap (h : ℝ) (hh : h ∈ Icc 0 H) : v+h ∈ Icc v (lowest S (x+d)) :=
    ⟨by linarith [hh.1],by unfold H at hh; linarith [hh.2]⟩
  have hBase (u : ℝ) (hu : u ∈ Icc v (lowest S (x+d))) (i : ι) (hi : i ≠ B.first) :
      u < baseGap S i :=
    (hu.2.trans_lt ((lowest_in_first_gap S B (x+d) (by positivity) hv hDist).2)).trans_le
      (B.second_le i hi)
  have hNonneg (h : ℝ) (hh : h ∈ Icc 0 H) : 0 < R h := by
    have hu := hMap h hh
    have hCross : 0 ≤ crossSlope S B.first (v+h) v := by
      apply Finset.sum_nonneg
      intro i hi
      have hi' := (Finset.mem_erase.mp hi).1
      exact div_nonneg (S.w_nonneg i)
        (mul_nonneg (sub_pos.mpr (hBase _ hu i hi')).le (sub_pos.mpr (hBase _ hV i hi')).le)
    have hu' : baseGap S B.first ≤ v+h := (basal_floor S B x hx).trans hu.1
    have hv' : baseGap S B.first ≤ v := basal_floor S B x hx
    have hN : 0 < S.w B.first+((v+h)-baseGap S B.first)*(v-baseGap S B.first)*crossSlope S B.first (v+h) v :=
      add_pos_of_pos_of_nonneg (hv B.first)
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hv')) hCross)
    exact mul_pos (div_pos hN (mul_pos (hD _ hu).1 (hD _ hV).1)) (inv_pos.mpr (hD _ hu).2)
  have hSmooth : ContDiffOn ℝ 1 R (Icc 0 H) := by
    intro h hh
    have hu := hMap h hh
    let f : ℝ → ℝ := fun y => v+y
    have hf : ContDiffAt ℝ 1 f h := contDiffAt_const.add contDiffAt_id
    have hCross : ContDiffAt ℝ 1 (fun y => crossSlope S B.first (f y) v) h := by
      unfold crossSlope
      apply ContDiffAt.sum
      intro i hi
      have hi' := (Finset.mem_erase.mp hi).1
      exact contDiffAt_const.div ((contDiffAt_const.sub hf).mul contDiffAt_const)
        (mul_ne_zero (sub_pos.mpr (hBase _ hu i hi')).ne' (sub_pos.mpr (hBase _ hV i hi')).ne')
    have hSum : ContDiffAt ℝ 1 (fun y => regularSum S B.first (f y)) h := by
      unfold regularSum
      apply ContDiffAt.sum
      intro i hi
      exact contDiffAt_const.div (contDiffAt_const.sub hf)
        (sub_pos.mpr (hBase _ hu i (Finset.mem_erase.mp hi).1)).ne'
    have hSlope : ContDiffAt ℝ 1 (fun y => regularSlope S B.first (f y)) h := by
      unfold regularSlope
      apply ContDiffAt.sum
      intro i hi
      exact contDiffAt_const.div ((contDiffAt_const.sub hf).pow 2)
        (pow_ne_zero _ (sub_pos.mpr (hBase _ hu i (Finset.mem_erase.mp hi).1)).ne')
    have hOffset : ContDiffAt ℝ 1 (fun y => f y-baseGap S B.first) h := hf.sub contDiffAt_const
    have hDen : ContDiffAt ℝ 1 (fun y => chartDen S B.first (f y)) h :=
      contDiffAt_const.sub (hOffset.mul hSum)
    have hChartSlope : ContDiffAt ℝ 1 (fun y => chartSlope S B.first (f y)) h :=
      (contDiffAt_const.add ((hOffset.pow 2).mul hSlope)).div (hDen.pow 2)
        (pow_ne_zero _ (hD _ hu).1.ne')
    have hNum : ContDiffAt ℝ 1 (fun y => S.w B.first+(f y-baseGap S B.first)*
          (v-baseGap S B.first)*crossSlope S B.first (f y) v) h :=
      contDiffAt_const.add ((hOffset.mul (contDiffAt_const :
        ContDiffAt ℝ 1 (fun _ : ℝ => v-baseGap S B.first) h)).mul hCross)
    exact ((hNum.div (hDen.mul contDiffAt_const) (mul_ne_zero (hD _ hu).1.ne' (hD _ hV).1.ne')).mul
      (hChartSlope.inv (hD _ hu).2.ne')).contDiffWithinAt
  have hL := hSmooth.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hH) hSmooth.continuousOn
  refine ⟨(regularRatio_measurable S B.first v).comp (measurable_const.add measurable_id),?_,
    hL, R z,hNonneg z hz,fun _ h => hm h⟩
  unfold R
  rw [add_zero]
  exact regularRatio_diag S B.first v (hD _ hV).2.ne'

#print axioms loadRatio_regular_eq
#print axioms regularRatio_diag
#print axioms lowest_ratio_regular

end
end SAQG.Full.Dynamics.LowestLoadedRatio
