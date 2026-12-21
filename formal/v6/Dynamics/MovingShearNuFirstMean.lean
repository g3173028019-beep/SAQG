import Dynamics.MovingShearCommonMeans
import Dynamics.MovingShearNuBase
import Mathlib.MeasureTheory.Integral.Layercake

/-! Exact first mean of the original compliance ν, tied to the
same finite body's weighted mean at each load. -/
namespace SAQG.Full.Dynamics.MovingShearNuFirstMean
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular MeasureTheory Filter Set
open MovingShearCommonMeans MovingShearNuBase MovingShearUVAnchor
open scoped BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 650000

variable {ι : Type*} [Fintype ι]

theorem actual_guide_minus_edge_atTop (S : SpectralPort ι) :
    Tendsto (fun R : ℝ => guideF S.dynamics R-guideF S.dynamics 0) atTop atTop := by
  let m := ∑ i,S.w i*S.mass i^2
  let e := guideF S.dynamics 0
  refine tendsto_atTop.2 fun y => ?_
  have X := (original_compliance_inverse_offset_limit S).eventually
    (Ioi_mem_nhds (show m-1<m by linarith))
  filter_upwards [X,eventually_ge_atTop (y+e-m+1)] with R hR hR'
  change y≤guideF S.dynamics R-e
  change m-1<guideF S.dynamics R-R at hR
  linarith

theorem original_measured_nu_first_mean (S : SpectralPort ι) (δ : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    Integrable id (actualNu S δ hd hg) ∧
      (∫ y, y ∂actualNu S δ hd hg) = ∑ i,S.w i*S.mass i^2 := by
  let ν := actualNu S δ hd hg
  let e := guideF S.dynamics 0
  let m := ∑ i,S.w i*S.mass i^2
  let W := fun t : ℝ => ν.real (Ioi (t+e))
  let b := fun R : ℝ => guideF S.dynamics R-e
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit S.dynamics δ hd (S.dynamics_gap δ hg)⟩
  have MW : Measurable W := by
    have H : Antitone (fun t : ℝ => ν (Ioi (t+e))) := by
      intro t u h
      exact measure_mono (Ioi_subset_Ioi (add_le_add h le_rfl))
    exact H.measurable.ennreal_toReal
  have WI (R : ℝ) : IntegrableOn W (Ioc 0 (b R)) := by
    refine (integrable_const (1:ℝ)).mono' MW.aestronglyMeasurable ?_
    exact ae_of_all _ fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤W t from ENNReal.toReal_nonneg)]
      exact measureReal_le_one
  have E (R : ℝ) (r : 0<R) :
      (∫ t in 0..b R, W t)=guideF S.dynamics R-e-R := by
    unfold W
    rw [intervalIntegral.integral_comp_add_right (fun y=>ν.real (Ioi y)) e]
    have H : e≤guideF S.dynamics R := original_guide_cutoff_endpoints S δ R hd hg r
    rw [zero_add,show b R+e=guideF S.dynamics R by unfold b; ring,
      intervalIntegral.integral_of_le H,integral_Ioc_eq_integral_Ioo]
    have J : (∫ y in Ioo e (guideF S.dynamics R), ν.real (Ioi y)) =
       ∫ y in Ioo e (guideF S.dynamics R),
          1-guideCDF S.dynamics δ hd (S.dynamics_gap δ hg) y :=
      setIntegral_congr_fun measurableSet_Ioo (fun y _ => original_compliance_real_tail_eq S δ hd hg y)
    rw [J]
    exact original_truncated_compliance_missing_mass S δ R hd hg r
  have L : Tendsto (fun R : ℝ => ∫ t in 0..b R, W t) atTop (𝓝 (m-e)) := by
    apply ((original_compliance_inverse_offset_limit S).sub_const e).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R r
    rw [E R r]
    ring
  have L' : Tendsto (fun R : ℝ => ∫ t in 0..b R, ‖W t‖) atTop (𝓝 (m-e)) := by
    simp_rw [Real.norm_eq_abs, show ∀ t, |W t|=W t from
      fun _ => abs_of_nonneg ENNReal.toReal_nonneg]
    exact L
  have I : IntegrableOn W (Ioi (0:ℝ)) :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto (m-e) 0 WI (actual_guide_minus_edge_atTop S) L'
  have Wm : ∫ t in Ioi (0:ℝ), W t =m-e :=
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 I
      (actual_guide_minus_edge_atTop S)) L
  have O : ∀ᵐ y ∂ν, 0≤y-e :=
    (original_nu_ae_occupied S δ hd hg).mono fun _ hy => sub_nonneg.mpr hy
  have SMeas : Measurable (fun y : ℝ => y-e) := by fun_prop
  have LC := lintegral_eq_lintegral_meas_lt ν O SMeas.aemeasurable
  have SetE (t : ℝ) : {a : ℝ | t<a-e}=Ioi (t+e) := by
    ext a
    change t<a-e ↔ t+e<a
    constructor <;> intro h <;> linarith
  simp_rw [SetE] at LC
  have LI : (∫⁻ y, ENNReal.ofReal (y-e) ∂ν)<∞ := by
    rw [LC]
    have H := (hasFiniteIntegral_iff_ofReal
      (ae_of_all (volume.restrict (Ioi (0:ℝ))) (fun t : ℝ => (show 0≤W t from ENNReal.toReal_nonneg)))).1 I.2
    have E' : (∫⁻ t in Ioi (0:ℝ), ν (Ioi (t+e))) =
        ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (W t) := by
      apply lintegral_congr
      intro t
      exact (ENNReal.ofReal_toReal (measure_ne_top ν (Ioi (t+e)))).symm
    rw [E']
    exact H
  have FI : Integrable (fun y : ℝ => y-e) ν :=
    ⟨SMeas.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal O).2 LI⟩
  have FMI := FI.integral_eq_integral_meas_lt O
  simp_rw [SetE] at FMI
  have F' : ∫ y, y-e ∂ν=m-e := FMI.trans Wm
  have IU : Integrable (fun y : ℝ => (y-e)+e) ν := FI.add (integrable_const e)
  simp only [sub_add_cancel] at IU
  refine ⟨IU,?_⟩
  have FC := integral_sub IU (integrable_const e)
  have U : ν.real univ=1 := by simp [Measure.real,measure_univ]
  rw [F',integral_const,U,one_smul] at FC
  change (∫ y : ℝ, y ∂ν)=m
  linarith only [FC]

variable [DecidableEq ι]

theorem original_pair_and_compliance_share_first_mean (S : SpectralPort ι) (δ c : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hc : 0≤c) :
    (∫ y, y+c ∂actualNu S δ hd hg) =
      ∑ i, (loadedPort S c hc).p i*(loadedPort S c hc).mass i := by
  let _ : IsProbabilityMeasure (actualNu S δ hd hg) :=
    ⟨guide_measure_unit S.dynamics δ hd (S.dynamics_gap δ hg)⟩
  have H := original_measured_nu_first_mean S δ hd hg
  have U : (actualNu S δ hd hg).real univ=1 := by simp [Measure.real,measure_univ]
  have J : Integrable (fun y : ℝ=>y) (actualNu S δ hd hg) := H.1
  rw [integral_add J (integrable_const c),H.2,integral_const,U,one_smul]
  exact (original_first_loaded_mass_moment S c hc).symm

#print axioms actual_guide_minus_edge_atTop
#print axioms original_measured_nu_first_mean
#print axioms original_pair_and_compliance_share_first_mean
end
end SAQG.Full.Dynamics.MovingShearNuFirstMean
