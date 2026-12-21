import Release.MeasuredFirstPhase
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Two genuine ingredients for the first-window phase derivative:
the prepared removable secular ratio is ordinary smooth on a two-sided
neighborhood of the opening, and the true Abel averaging differentiates
under its singular but integrable weight. This module does not identify
differentiability of the real principal value of the full K. -/
namespace SAQG.Release.Section32
open Set Filter MeasureTheory
open scoped Topology ContDiff
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedChart
open SAQG.Full.Dynamics.LowestLoadedRatio
open SAQG.Release.FirstBandProfile
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem original_actual_opening_ratio_smooth
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0≤x)
    (hv : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S)) :
    ContDiffAt ℝ ∞ (fun h=>regularRatio S B.first (lowest S x+h) (lowest S x)) 0 := by
  let v := lowest S x
  let f : ℝ→ℝ := fun h=>v+h
  have P (i : ι) (I : i≠B.first) : v<baseGap S i := by
    rcases hx.eq_or_lt with h|h
    · subst x
      change lowest S 0 < _
      rw [zero_load_first S B]
      exact B.strictly_first i I
    · exact (lowest_in_first_gap S B x h hv hd).2.trans_le (B.second_le i I)
  have N (i : ι) (I : i≠B.first) : baseGap S i-v≠0 := (sub_pos.mpr (P i I)).ne'
  have C : chartDen S B.first v≠0 := chart_denom_nonzero S B x hx hv hd
  have D : chartSlope S B.first v≠0 := by
    unfold chartSlope
    exact (div_pos (add_pos_of_pos_of_nonneg (hv B.first)
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _=>div_nonneg (S.w_nonneg i)
        (sq_nonneg _)))) (sq_pos_of_ne_zero C)).ne'
  have hf : ContDiffAt ℝ ∞ f 0 := contDiffAt_const.add contDiffAt_id
  have F₀ : f 0=v := add_zero _
  have hCross : ContDiffAt ℝ ∞ (fun y => crossSlope S B.first (f y) v) 0 := by
    unfold crossSlope
    apply ContDiffAt.sum
    intro i hi
    have hi' := (Finset.mem_erase.mp hi).1
    exact contDiffAt_const.div ((contDiffAt_const.sub hf).mul contDiffAt_const)
      (by change (baseGap S i-f 0)*(baseGap S i-v)≠0; rw [F₀]; exact mul_ne_zero (N i hi') (N i hi'))
  have hSum : ContDiffAt ℝ ∞ (fun y => regularSum S B.first (f y)) 0 := by
    unfold regularSum
    apply ContDiffAt.sum
    intro i hi
    exact contDiffAt_const.div (contDiffAt_const.sub hf)
      (by change baseGap S i-f 0≠0; rw [F₀]; exact N i (Finset.mem_erase.mp hi).1)
  have hSlope : ContDiffAt ℝ ∞ (fun y => regularSlope S B.first (f y)) 0 := by
    unfold regularSlope
    apply ContDiffAt.sum
    intro i hi
    exact contDiffAt_const.div ((contDiffAt_const.sub hf).pow 2)
      (by change (baseGap S i-f 0)^2≠0; rw [F₀]; exact pow_ne_zero _ (N i (Finset.mem_erase.mp hi).1))
  have hOffset : ContDiffAt ℝ ∞ (fun y => f y-baseGap S B.first) 0 := hf.sub contDiffAt_const
  have hDen : ContDiffAt ℝ ∞ (fun y => chartDen S B.first (f y)) 0 :=
    contDiffAt_const.sub (hOffset.mul hSum)
  have hChartSlope : ContDiffAt ℝ ∞ (fun y => chartSlope S B.first (f y)) 0 :=
    (contDiffAt_const.add ((hOffset.pow 2).mul hSlope)).div (hDen.pow 2)
      (by change (chartDen S B.first (f 0))^2≠0; rw [F₀]; exact pow_ne_zero _ C)
  have hNum : ContDiffAt ℝ ∞ (fun y => S.w B.first+(f y-baseGap S B.first)*
        (v-baseGap S B.first)*crossSlope S B.first (f y) v) 0 :=
    contDiffAt_const.add ((hOffset.mul (contDiffAt_const :
      ContDiffAt ℝ ∞ (fun _ : ℝ => v-baseGap S B.first) 0)).mul hCross)
  change ContDiffAt ℝ ∞ (fun h=>regularRatio S B.first (f h) v) 0
  exact (hNum.div (hDen.mul contDiffAt_const)
    (by change chartDen S B.first (f 0)*chartDen S B.first v≠0; rw [F₀]; exact mul_ne_zero C C)).mul
    (hChartSlope.inv (by change chartSlope S B.first (f 0)≠0; rwa [F₀]))

private theorem opening_sample_mem (r d u : ℝ) (R : 0<r) (D : d∈Ioo (-r) r)
    (U : u∈Ioo (0:ℝ) 1) : d*u/4∈Icc (-r) r := by
  have H : |d|<r := abs_lt.2 D
  have M : |d| * u≤|d| := mul_le_of_le_one_right (abs_nonneg _) U.2.le
  have Z : |d*u/4|≤r := by
    rw [abs_div,abs_mul,abs_of_nonneg U.1.le,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith
  exact abs_le.1 Z

theorem original_actual_abel_average_derivative (R : ℝ→ℝ) (r d : ℝ)
    (mR : Measurable R) (rpos : 0<r)
    (smooth : ContDiffOn ℝ 1 R (Ioo (-(2*r)) (2*r))) (D : d∈Ioo (-r) r) :
    HasDerivAt (average R)
      (∫ u in Ioo (0:ℝ) 1,Threshold.betaWeight u*(deriv R (d*u/4)*(u/4))) d := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  have incl : Icc (-r) r ⊆ Ioo (-(2*r)) (2*r) := by
    intro x X
    exact ⟨by linarith [X.1],by linarith [X.2]⟩
  have cD := (smooth.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono incl
  have cR := smooth.continuousOn.mono incl
  let g : ℝ→ℝ→ℝ := fun t u=>Threshold.betaWeight u*R (t*u/4)
  let g' : ℝ→ℝ→ℝ := fun t u=>Threshold.betaWeight u*(deriv R (t*u/4)*(u/4))
  have M : Measurable Threshold.betaWeight := by unfold Threshold.betaWeight; fun_prop
  have Ag : ∀ t, AEStronglyMeasurable (g t) μ := by
    intro t
    exact (M.mul (mR.comp (by fun_prop))).aestronglyMeasurable
  have Ag' : ∀ t, AEStronglyMeasurable (g' t) μ := by
    intro t
    unfold g'
    exact (M.mul (((measurable_deriv R).comp (by fun_prop)).mul (by fun_prop))).aestronglyMeasurable
  obtain ⟨a,_,H₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : -r≤r)) cR.norm
  obtain ⟨b,_,H₁⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : -r≤r)) cD.norm
  have Ia : Integrable (g d) μ := by
    apply (Threshold.beta_weight_integrable.norm.mul_const ‖R a‖).mono' (Ag d)
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with u U
    unfold g
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (H₀ (opening_sample_mem r d u rpos D U)) (norm_nonneg _)
  have Ib : Integrable (fun u=>‖Threshold.betaWeight u‖*‖deriv R b‖) μ :=
    Threshold.beta_weight_integrable.norm.mul_const _
  have Bs : ∀ᵐ u ∂μ,∀ t∈Ioo (-r) r, ‖g' t u‖≤ ‖Threshold.betaWeight u‖*‖deriv R b‖ := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with u U t T
    unfold g'
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (show 0≤u/4 by linarith [U.1])]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (norm_nonneg _) (by linarith [U.2])).trans
        (H₁ (opening_sample_mem r t u rpos T U))) (norm_nonneg _)
  have Ds : ∀ᵐ u ∂μ,∀ t∈Ioo (-r) r, HasDerivAt (g · u) (g' t u) t := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with u U t T
    have X := incl (opening_sample_mem r t u rpos T U)
    have h := ((smooth _ X).contDiffAt (isOpen_Ioo.mem_nhds X)).differentiableAt one_ne_zero
    have L := ((hasDerivAt_id t).mul_const u).div_const 4
    simpa [Function.comp_def,smul_eq_mul,mul_comm (u/4) (deriv R (t*u/4))] using
      (h.hasDerivAt.scomp t L).const_mul (Threshold.betaWeight u)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds D)
    (.of_forall Ag) Ia (Ag' d) Bs Ib Ds).2

#print axioms original_actual_opening_ratio_smooth
#print axioms original_actual_abel_average_derivative
end
end SAQG.Release.Section32
