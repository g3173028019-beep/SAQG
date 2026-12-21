import Dynamics.MovingShearActualNuTail
import Dynamics.MovingShearUVMeasuredDifference
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-! The actual high-energy compliance law has a finite first mean but
an unbounded truncated second moment: the exact tail coefficient is
positive when distinct gaps are visible. -/
namespace SAQG.Full.Dynamics.MovingShearNuDivergence
open SAQG.Quantum MeasureTheory Filter Set
open MovingShearComplianceTail MovingShearActualNuTail MovingShearNuBase
open MovingShearUVMeasuredDifference
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 680000

variable {ι : Type*} [Fintype ι]

theorem original_nu_infinite_second_moment (S : SpectralPort ι)
    (δ : ℝ) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2)
    (vis : ∃ i j, 0<S.w i ∧ 0<S.w j ∧ S.mass i^2≠S.mass j^2) :
    (∫⁻ y, ENNReal.ofReal (y^2) ∂actualNu S δ hd hg)=∞ := by
  let ν := actualNu S δ hd hg
  let V := variance S
  have VP : 0<V := actual_visible_squared_mass_variance_pos S vis
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit S.dynamics δ hd (S.dynamics_gap δ hg)⟩
  obtain ⟨R,hR,hT⟩ := original_compliance_true_nu_tail_envelope S δ hd hg vis
  let g := fun t : ℝ => 2*t
  let mid := fun t : ℝ => ν.real (Ioi t)*g t
  have O : ∀ᵐ y ∂ν, 0≤y :=
    (original_nu_ae_occupied S δ hd hg).mono fun _ h =>
      hd.le.trans ((compliance_delta_floor S δ hd hg).trans h)
  have gp : ∀ᵐ t ∂volume.restrict (Ioi 0), 0≤g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t tP
    exact mul_nonneg (by norm_num) (show 0<t from tP).le
  have gi : ∀ t>0, IntervalIntegrable g volume 0 t := fun t _ =>
    (show Continuous g by unfold g; fun_prop).intervalIntegrable _ _
  have LC := lintegral_comp_eq_lintegral_meas_lt_mul ν O
    (show AEMeasurable (fun y : ℝ=>y) ν by fun_prop) gi gp
  have E (y : ℝ) : (∫ t in 0..y, g t)=y^2 := by
    unfold g
    rw [intervalIntegral.integral_const_mul,integral_id]
    ring
  simp_rw [E] at LC
  have HH : (∫⁻ y, ENNReal.ofReal (y^2) ∂ν) =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (mid t) := by
    rw [LC]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t _
    unfold mid
    change ν (Ioi t)*ENNReal.ofReal (g t)=ENNReal.ofReal ((ν (Ioi t)).toReal*g t)
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top ν (Ioi t))]
  by_contra! hFin
  have B : (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (mid t))<∞ := by
    rw [← HH]
    exact lt_top_iff_ne_top.2 hFin
  have BN : ∀ᵐ t ∂volume.restrict (Ioi 0), 0≤mid t := gp.mono fun _ h =>
    mul_nonneg ENNReal.toReal_nonneg h
  have BM : Measurable mid := by
    have M : Antitone (fun t : ℝ => ν (Ioi t)) := fun _ _ h => measure_mono (Ioi_subset_Ioi h)
    exact M.measurable.ennreal_toReal.mul (show Measurable g by unfold g; fun_prop)
  have BI : IntegrableOn mid (Ioi (0:ℝ)) :=
    ⟨BM.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal BN).2 B⟩
  have RP : 0<R := zero_lt_one.trans hR
  have AI := BI.mono_set (Ioi_subset_Ioi RP.le)
  have Z : IntegrableOn (fun t : ℝ => V*t^(-1:ℝ)) (Ioi R) := by
    refine AI.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hAT
    have AT : R<t := hAT
    have TP : 0<t := RP.trans AT
    have LB : V/(2*t^2) ≤ ν.real (Ioi t) := (hT t AT.le).1
    rw [Real.rpow_neg_one,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg VP.le (inv_nonneg.mpr TP.le))]
    calc
      V*t⁻¹ = (V/(2*t^2))*(2*t) := by field_simp [TP.ne']
      _ ≤ mid t := mul_le_mul_of_nonneg_right LB (by positivity)
  have P : IntegrableOn (fun t : ℝ => t^(-1:ℝ)) (Ioi R) := by
    have H := Z.const_mul V⁻¹
    change Integrable (fun t : ℝ => t^(-1:ℝ)) (volume.restrict (Ioi R))
    simpa only [← mul_assoc,inv_mul_cancel₀ VP.ne',one_mul] using H
  have C := (integrableOn_Ioi_rpow_iff RP).1 P
  exact (lt_irrefl (-1:ℝ)) C

theorem original_nu_truncated_second_moment_unbounded (S : SpectralPort ι)
    (δ : ℝ) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2)
    (vis : ∃ i j, 0<S.w i ∧ 0<S.w j ∧ S.mass i^2≠S.mass j^2) (K : ℝ) :
    ∃ R : ℝ, 0<R ∧ K<∫ y in Iic R, y^2 ∂actualNu S δ hd hg := by
  let ν := actualNu S δ hd hg
  let e := guideF S.dynamics 0
  have E : 0<e := hd.trans_le (compliance_delta_floor S δ hd hg)
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit S.dynamics δ hd (S.dynamics_gap δ hg)⟩
  let f := fun y : ℝ => ENNReal.ofReal (y^2)
  have FM : Measurable f := by unfold f; fun_prop
  have cover := aecover_Iic (μ:=ν) (tendsto_id : Tendsto (fun R : ℝ=>R) atTop atTop)
  have L := cover.lintegral_tendsto_of_countably_generated FM.aemeasurable
  have T : (∫⁻ y, f y ∂ν)=∞ := original_nu_infinite_second_moment S δ hd hg vis
  rw [T] at L
  have HG : ENNReal.ofReal K<∞ := ENNReal.ofReal_lt_top
  obtain ⟨R,RP,RL⟩ := ((eventually_gt_atTop (0:ℝ)).and (L.eventually (Ioi_mem_nhds HG))).exists
  have AE : ∀ᵐ y ∂ν.restrict (Iic R), e≤y ∧ y≤R := by
    filter_upwards [ae_restrict_of_ae (original_nu_ae_occupied S δ hd hg),
      ae_restrict_mem measurableSet_Iic] with y hY hR
    exact ⟨hY,hR⟩
  have I : IntegrableOn (fun y : ℝ=>y^2) (Iic R) ν := by
    refine (integrable_const (R^2)).mono' (by fun_prop) ?_
    filter_upwards [AE] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg y)]
    exact pow_le_pow_left₀ (E.le.trans hy.1) hy.2 2
  have H : (∫⁻ y in Iic R, f y ∂ν) = ENNReal.ofReal (∫ y in Iic R, y^2 ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal I (ae_of_all _ fun y=>sq_nonneg y)).symm
  exact ⟨R,RP,lt_of_not_ge fun h => (not_lt_of_ge (ENNReal.ofReal_le_ofReal h))
    (RL.trans_eq H)⟩

#print axioms original_nu_infinite_second_moment
#print axioms original_nu_truncated_second_moment_unbounded
end
end SAQG.Full.Dynamics.MovingShearNuDivergence
