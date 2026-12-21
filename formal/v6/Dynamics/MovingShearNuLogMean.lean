import Dynamics.MovingShearCommonLogCutoff
import Dynamics.MovingShearNuFirstMean
import Mathlib.MeasureTheory.Integral.Layercake

/-! True weighted log mean of the original Stieltjes ν. The log
cutoff is removed only after exact common momentum comparison. -/
namespace SAQG.Full.Dynamics.MovingShearNuLogMean
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular MeasureTheory Set Filter
open MovingShearCommonLogCutoff MovingShearNuBase MovingShearNuFirstMean MovingShearCommonMeans
open scoped BigOperators ENNReal Topology
noncomputable section
set_option maxHeartbeats 720000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem original_pair_and_compliance_share_log_mean (S : SpectralPort ι) (δ c : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hc : 0≤c) :
    Integrable (fun y => Real.log (y+c)) (actualNu S δ hd hg) ∧
    (∫ y, Real.log (y+c) ∂actualNu S δ hd hg)=
      ∑ i, (loadedPort S c hc).p i*Real.log ((loadedPort S c hc).mass i) := by
  let ν := actualNu S δ hd hg
  let e := guideF S.dynamics 0
  let m := ∑ i,(loadedPort S c hc).p i*Real.log ((loadedPort S c hc).mass i)
  let b := fun R : ℝ => guideF S.dynamics R-e
  let g := fun t : ℝ => (t+(e+c))⁻¹
  let W := fun t : ℝ => ν.real (Ioi (t+e))*g t
  let A := fun y : ℝ => Real.log (y+c)-Real.log (e+c)
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit S.dynamics δ hd (S.dynamics_gap δ hg)⟩
  have E : 0<e := by
    rw [show e=guideF S.dynamics 0 from rfl,guideF_matches S.dynamics 0 le_rfl]
    apply inv_pos.2
    simpa [compressedPort] using
      (compressedPort_bound S.dynamics 0 0 δ le_rfl le_rfl hd (S.dynamics_gap δ hg)).1
  have EC : 0<e+c := by linarith
  have WN (t : ℝ) (h : 0≤t) : 0≤W t :=
    mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (by linarith))
  have MW : Measurable W := by
    have H : Antitone (fun t : ℝ => ν (Ioi (t+e))) := by
      intro t u h
      exact measure_mono (Ioi_subset_Ioi (add_le_add h le_rfl))
    exact H.measurable.ennreal_toReal.mul (show Measurable g by unfold g; fun_prop)
  have WI (R : ℝ) : IntegrableOn W (Ioc 0 (b R)) := by
    refine (integrable_const (e+c)⁻¹).mono' MW.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (WN t ht.1.le)]
    have GC : 0≤g t := inv_nonneg.mpr (by linarith [ht.1])
    calc
      W t≤1*g t := mul_le_mul_of_nonneg_right measureReal_le_one GC
      _=g t := one_mul _
      _≤(e+c)⁻¹ := inv_anti₀ EC (by linarith [ht.1])
  have B (R : ℝ) (hR : 0<R) : 0≤b R :=
    sub_nonneg.mpr (original_guide_cutoff_endpoints S δ R hd hg hR)
  have L : Tendsto (fun R : ℝ => ∫ t in 0..b R, W t) atTop
      (𝓝 (m-Real.log (e+c))) := by
    apply (original_compliance_log_cutoff_limit S δ c hd hg hc).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    have EU : e≤guideF S.dynamics R := sub_nonneg.mp (B R hR)
    have Q (t : ℝ) : W t=ν.real (Ioi (t+e))*((t+e)+c)⁻¹ := by unfold W g; rw [add_assoc]
    change (∫ y in Ioo (guideF S.dynamics 0) (guideF S.dynamics R),
      (1-guideCDF S.dynamics δ hd (S.dynamics_gap δ hg) y)*(y+c)⁻¹) = ∫ t in 0..b R, W t
    simp_rw [Q]
    rw [intervalIntegral.integral_comp_add_right (fun y : ℝ => ν.real (Ioi y)*(y+c)⁻¹) e,
      zero_add,show b R+e=guideF S.dynamics R by unfold b; ring,
      intervalIntegral.integral_of_le EU,integral_Ioc_eq_integral_Ioo]
    have J : (∫ y in Ioo e (guideF S.dynamics R), ν.real (Ioi y)*(y+c)⁻¹) =
        ∫ y in Ioo e (guideF S.dynamics R),
          (1-guideCDF S.dynamics δ hd (S.dynamics_gap δ hg) y)*(y+c)⁻¹ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro y _
      change ν.real (Ioi y)*(y+c)⁻¹=_
      rw [show ν.real (Ioi y)=1-guideCDF S.dynamics δ hd (S.dynamics_gap δ hg) y
        from original_compliance_real_tail_eq S δ hd hg y]
    rw [J]
  have L' : Tendsto (fun R : ℝ => ∫ t in 0..b R, ‖W t‖) atTop
      (𝓝 (m-Real.log (e+c))) := by
    apply L.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    rw [intervalIntegral.integral_of_le (B R hR),intervalIntegral.integral_of_le (B R hR)]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      (Real.norm_of_nonneg (WN t ht.1.le)).symm
  have I : IntegrableOn W (Ioi (0:ℝ)) :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto _ 0 WI (actual_guide_minus_edge_atTop S) L'
  have Wm : ∫ t in Ioi (0:ℝ), W t =m-Real.log (e+c) :=
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 I
      (actual_guide_minus_edge_atTop S)) L
  have O := original_nu_ae_occupied S δ hd hg
  have SF : ∀ᵐ y ∂ν, 0≤y-e := O.mono fun _ h => sub_nonneg.mpr h
  have GP : ∀ᵐ t ∂volume.restrict (Ioi 0), 0≤g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact inv_nonneg.mpr (by linarith [show 0<t from ht])
  have GI (t : ℝ) (tP : 0<t) : IntervalIntegrable g volume 0 t := by
    have H : ContinuousOn g (Icc 0 t) := fun x hx =>
      ((continuousAt_id.add continuousAt_const).inv₀ (show x+(e+c)≠0
        from (add_pos_of_nonneg_of_pos hx.1 EC).ne')).continuousWithinAt
    exact H.intervalIntegrable_of_Icc tP.le
  have LC := lintegral_comp_eq_lintegral_meas_lt_mul ν SF
    (show AEMeasurable (fun y : ℝ => y-e) ν by fun_prop) GI GP
  have EQ : ∀ᵐ y ∂ν, ENNReal.ofReal (∫ t in 0..(y-e), g t)=ENNReal.ofReal (A y) := by
    filter_upwards [O] with y hy
    have H : 0<y+c := by linarith
    unfold g A
    rw [intervalIntegral.integral_comp_add_right (fun t : ℝ=>t⁻¹) (e+c),
      zero_add,show y-e+(e+c)=y+c by ring,integral_inv_of_pos EC H,
      Real.log_div H.ne' EC.ne']
  rw [lintegral_congr_ae EQ] at LC
  have K : (∫⁻ y, ENNReal.ofReal (A y) ∂ν)=∫⁻ t in Ioi 0, ENNReal.ofReal (W t) := by
    rw [LC]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t _
    have ST : {a : ℝ | t<a-e}=Ioi (t+e) := by
      ext a
      change t<a-e ↔ t+e<a
      constructor <;> intro h <;> linarith
    change ν {a : ℝ | t<a-e} * ENNReal.ofReal (g t)=ENNReal.ofReal (W t)
    rw [ST]
    unfold W Measure.real
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top ν (Ioi (t+e)))]
  have WA : 0 ≤ᵐ[volume.restrict (Ioi 0)] W :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => WN t ht.le)
  have AP : 0 ≤ᵐ[ν] A := O.mono fun y hy =>
    sub_nonneg.mpr (Real.log_le_log EC (add_le_add hy le_rfl))
  have AM : Measurable A :=
    (Real.measurable_log.comp (measurable_id.add measurable_const)).sub measurable_const
  have AI : Integrable A ν := by
    refine ⟨AM.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal AP).2 ?_⟩
    rw [K]
    exact (hasFiniteIntegral_iff_ofReal WA).1 I.2
  have Amean : ∫ y, A y ∂ν=m-Real.log (e+c) := by
    rw [integral_eq_lintegral_of_nonneg_ae AP AM.aestronglyMeasurable,K,
      ← integral_eq_lintegral_of_nonneg_ae WA MW.aestronglyMeasurable]
    exact Wm
  have FI := AI.add (integrable_const (Real.log (e+c)))
  change Integrable (fun y=>Real.log (y+c)-Real.log (e+c)+Real.log (e+c)) ν at FI
  have FI' : Integrable (fun y=>Real.log (y+c)) ν := by simpa only [sub_add_cancel] using FI
  have R := integral_sub FI' (integrable_const (Real.log (e+c)))
  have U : ν.real univ=1 := by simp [Measure.real,measure_univ]
  change (∫ y, A y ∂ν) = _ at R
  rw [Amean,integral_const,U,one_smul] at R
  refine ⟨FI',?_⟩
  change (∫ y,Real.log (y+c) ∂ν)=m
  linarith only [R]

#print axioms original_pair_and_compliance_share_log_mean
end
end SAQG.Full.Dynamics.MovingShearNuLogMean
