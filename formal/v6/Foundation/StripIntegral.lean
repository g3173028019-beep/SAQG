import Foundation.LocalNoetherBox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Genuine Bochner integrals on a closed-width strip. Time
differentiation is justified by a compact derivative bound; the
spatial derivative is integrated by the Banach-valued FTC. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

abbrev StripPoint := ℝ × ℝ
def stripTime : StripPoint := (1,0)
def stripSpace : StripPoint := (0,1)

noncomputable def stripDt (F : StripPoint → Mat3) (x : StripPoint) : Mat3 := dM F x stripTime
noncomputable def stripDs (F : StripPoint → Mat3) (x : StripPoint) : Mat3 := dM F x stripSpace

theorem stripDt_continuous (F : StripPoint → Mat3) (hF : ContDiff ℝ 1 F) : Continuous (stripDt F) :=
  (ContinuousLinearMap.apply ℝ Mat3 stripTime).continuous.comp (hF.continuous_fderiv (by decide))

theorem stripDs_continuous (F : StripPoint → Mat3) (hF : ContDiff ℝ 1 F) : Continuous (stripDs F) :=
  (ContinuousLinearMap.apply ℝ Mat3 stripSpace).continuous.comp (hF.continuous_fderiv (by decide))

theorem stripDt_hasDerivAt (F : StripPoint → Mat3) (hF : ContDiff ℝ 1 F) (t s : ℝ) :
    HasDerivAt (fun u : ℝ => F (u,s)) (stripDt F (t,s)) t := by
  have h := (hF.differentiable (by decide) (t,s)).hasFDerivAt
  have hj : HasDerivAt (fun u : ℝ => (u,s)) stripTime t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  exact h.comp_hasDerivAt t hj

theorem stripDs_hasDerivAt (F : StripPoint → Mat3) (hF : ContDiff ℝ 1 F) (t s : ℝ) :
    HasDerivAt (fun u : ℝ => F (t,u)) (stripDs F (t,s)) s := by
  have h := (hF.differentiable (by decide) (t,s)).hasFDerivAt
  have hj : HasDerivAt (fun u : ℝ => (t,u)) stripSpace s :=
    (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
  exact h.comp_hasDerivAt s hj

noncomputable def stripIntegral (F : StripPoint → Mat3) (l r t : ℝ) : Mat3 :=
  ∫ s in l..r, F (t,s)

theorem stripIntervalIntegrable (F : StripPoint → Mat3) (hF : Continuous F) (l r t : ℝ) :
    IntervalIntegrable (fun s => F (t,s)) volume l r :=
  (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable l r

theorem stripIntegral_time_hasDerivAt (F : StripPoint → Mat3) (hF : ContDiff ℝ 1 F)
    (l r t : ℝ) (hlr : l ≤ r) :
    HasDerivAt (stripIntegral F l r) (stripIntegral (stripDt F) l r t) t := by
  let μ : Measure ℝ := volume.restrict (Ioc l r)
  let K := Icc (t-1) (t+1) ×ˢ Icc l r
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hK.bddAbove_image ((stripDt_continuous F hF).norm.continuousOn)
  have hi : Integrable (fun _ : ℝ => M) μ :=
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hF0 : Integrable (fun s => F (t,s)) μ :=
    ((hF.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hF' : AEStronglyMeasurable (fun s => stripDt F (t,s)) μ :=
    ((stripDt_continuous F hF).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u s => F (u,s)) (F' := fun u s => stripDt F (u,s))
    (s := Ioo (t-1) (t+1)) (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall (fun _ =>
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
    hF0 hF' ?_ hi ?_).2
  · change HasDerivAt (fun u => ∫ s in l..r, F (u,s)) (∫ s in l..r, stripDt F (t,s)) t
    simp only [intervalIntegral.integral_of_le hlr]
    exact hD
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := l) (b := r))] with s hs
    intro u hu
    exact hM ⟨(u,s),⟨⟨hu.1.le,hu.2.le⟩,⟨hs.1.le,hs.2⟩⟩,rfl⟩
  · exact Eventually.of_forall (fun s u _ => stripDt_hasDerivAt F hF u s)

theorem stripIntegral_spatial_FTC (F : StripPoint → Mat3) (hF : ContDiff ℝ 1 F) (l r t : ℝ) :
    stripIntegral (stripDs F) l r t = F (t,r)-F (t,l) := by
  unfold stripIntegral
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => stripDs_hasDerivAt F hF t s)
    (stripIntervalIntegrable (stripDs F) (stripDs_continuous F hF) l r t)

noncomputable def stripCommCLM (K : Mat3) : Mat3 →L[ℝ] Mat3 :=
  (show Mat3 →ₗ[ℝ] Mat3 from
    { toFun := comm K
      map_add' m n := comm_add_right_noether K m n
      map_smul' c m := comm_const_smul_noether c K m }).toContinuousLinearMap

theorem stripIntegral_const_comm (F : StripPoint → Mat3) (hF : Continuous F)
    (K : Mat3) (l r t : ℝ) :
    stripIntegral (fun x => comm K (F x)) l r t = comm K (stripIntegral F l r t) :=
  (stripCommCLM K).intervalIntegral_comp_comm (stripIntervalIntegrable F hF l r t)

end SAQG.Foundation.WessZumino
