import Release.Section32ActualOpeningRatio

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

private theorem opening_sample_mem (r d u : ℝ) (R : 0<r) (D : d∈Ioo (-r) r)
    (U : u∈Ioo (0:ℝ) 1) : d*u/4∈Icc (-r) r := by
  have H : |d|<r := abs_lt.2 D
  have M : |d| * u≤|d| := mul_le_of_le_one_right (abs_nonneg _) U.2.le
  have Z : |d*u/4|≤r := by
    rw [abs_div,abs_mul,abs_of_nonneg U.1.le,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith
  exact abs_le.1 Z

theorem original_abel_average_contDiffAt
    (R : ℝ→ℝ) (r : ℝ) (mR : Measurable R) (rpos : 0<r)
    (smooth : ContDiffOn ℝ 1 R (Ioo (-(2*r)) (2*r))) :
    ContDiffAt ℝ 1 (average R) 0 := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  let A' : ℝ→ℝ := fun d=>∫ u,Threshold.betaWeight u*(deriv R (d*u/4)*(u/4)) ∂μ
  have incl : Icc (-r) r ⊆ Ioo (-(2*r)) (2*r) := by
    intro x X
    exact ⟨by linarith [X.1],by linarith [X.2]⟩
  have cD' := smooth.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have cD := cD'.mono incl
  obtain ⟨b,_,H₁⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : -r≤r)) cD.norm
  have M : Measurable Threshold.betaWeight := by unfold Threshold.betaWeight; fun_prop
  have cA (x : ℝ) (X : x∈Ioo (-r) r) : ContinuousAt A' x := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun u=>‖Threshold.betaWeight u‖*‖deriv R b‖)
    · exact .of_forall fun d=>(M.mul (((measurable_deriv R).comp
        (show Measurable (fun u : ℝ=>d*u/4) by fun_prop)).mul (by fun_prop))).aestronglyMeasurable
    · filter_upwards [isOpen_Ioo.mem_nhds X] with d D
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with u U
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (show 0≤u/4 by linarith [U.1])]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right (norm_nonneg _) (by linarith [U.2])).trans
          (H₁ (opening_sample_mem r d u rpos D U))) (norm_nonneg _)
    · exact Threshold.beta_weight_integrable.norm.mul_const _
    · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with u U
      have L : ContinuousAt (fun d : ℝ=>d*u/4) x := by fun_prop
      have C := incl (opening_sample_mem r x u rpos X U)
      have LC : ContinuousAt (deriv R ∘ fun d : ℝ=>d*u/4) x :=
        ((cD' _ C).continuousAt (isOpen_Ioo.mem_nhds C)).comp (f:=fun d : ℝ=>d*u/4) (x:=x) L
      exact ((LC.mul_const (u/4)).const_mul (Threshold.betaWeight u)).tendsto
  rw [show (1:ℕ∞ω)=(0:ℕ)+1 by simp,contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun t=>ContinuousLinearMap.smulRight (1:ℝ→L[ℝ] ℝ) (A' t),
    ⟨Ioo (-r) r,isOpen_Ioo.mem_nhds ⟨by linarith,rpos⟩,?_⟩,?_⟩
  · intro t T
    exact (original_actual_abel_average_derivative R r t mR rpos smooth T).hasFDerivAt
  · apply contDiffAt_zero.2
    refine ⟨Ioo (-r) r,isOpen_Ioo.mem_nhds ⟨by linarith,rpos⟩,?_⟩
    intro x X
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (1:ℝ→L[ℝ] ℝ)).continuous.continuousAt.comp
      (cA x X)).continuousWithinAt

theorem original_measured_opening_abel_factor_C1
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0≤x)
    (hv : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S)) :
    ContDiffAt ℝ 1 (average (fun h=>regularRatio S B.first (lowest S x+h) (lowest S x))) 0 := by
  let R : ℝ→ℝ := fun h=>regularRatio S B.first (lowest S x+h) (lowest S x)
  have H : ContDiffAt ℝ ∞ R 0 := original_actual_opening_ratio_smooth S B x hx hv hd
  obtain ⟨U,UN,UC⟩ := H.contDiffOn (m:=1) (by simp) (by simp)
  obtain ⟨ε,E,EE⟩ := Metric.mem_nhds_iff.1 UN
  have rpos : 0<ε/3 := by linarith
  have sub : Ioo (-(2*(ε/3))) (2*(ε/3))⊆U := by
    intro t T
    apply EE
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact abs_lt.2 ⟨by linarith [T.1],by linarith [T.2]⟩
  exact original_abel_average_contDiffAt R (ε/3)
    ((regularRatio_measurable S B.first (lowest S x)).comp (measurable_const.add measurable_id))
    rpos (UC.mono sub)

#print axioms original_abel_average_contDiffAt
#print axioms original_measured_opening_abel_factor_C1
end
end SAQG.Release.Section32
