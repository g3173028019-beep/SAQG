import Dynamics.MovingShearNuFirstMean
import Dynamics.MovingShearActualNuTail
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Uniform O(U⁻¹) genuine first tail moment from the original ν's
exact positive inverse-square survival law. -/
namespace SAQG.Full.Dynamics.MovingShearNuFirstTail
open SAQG.Quantum MeasureTheory Filter Set
open MovingShearNuBase MovingShearNuFirstMean MovingShearActualNuTail
open MovingShearComplianceTail
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 680000

variable {ι : Type*} [Fintype ι]

private theorem inverse_square_shifted (U : ℝ) (UP : 0<U) :
    IntegrableOn (fun t : ℝ => ((U+t)^2)⁻¹) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), ((U+t)^2)⁻¹)=U⁻¹ := by
  let f := fun t : ℝ => -((U+t)⁻¹)
  let D := fun t : ℝ => ((U+t)^2)⁻¹
  have H (t : ℝ) (ht : t∈Ici 0) : HasDerivAt f (D t) t := by
    have P : U+t≠0 := (add_pos_of_pos_of_nonneg UP ht).ne'
    have J := (((hasDerivAt_id t).const_add U).inv P).neg
    change HasDerivAt (fun x : ℝ=> -(U+x)⁻¹) _ t at J
    simpa only [f,D,id_eq,neg_div,one_div,neg_neg] using J
  have L0 : Tendsto (fun t : ℝ=>U+t) atTop atTop :=
    tendsto_atTop_mono (fun t=>le_add_of_nonneg_left UP.le) tendsto_id
  have L : Tendsto f atTop (𝓝 0) := by
    simpa only [f,neg_zero,Function.comp_apply] using
      ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp L0).neg
  have N (t : ℝ) (_ : t∈Ioi 0) : 0≤D t := inv_nonneg.mpr (sq_nonneg _)
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' H N L,
    by simpa only [D,f,zero_sub,neg_neg,add_zero] using integral_Ioi_of_hasDerivAt_of_nonneg' H N L⟩

theorem original_nu_uniform_first_tail (S : SpectralPort ι) (δ : ℝ) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2)
    (vis : ∃ i j, 0<S.w i ∧ 0<S.w j ∧ S.mass i^2≠S.mass j^2) :
    ∃ R : ℝ, 1<R ∧ ∀ U≥R,
      (∫ y in Ioi U, y ∂actualNu S δ hd hg)≤4*variance S/U := by
  let ν := actualNu S δ hd hg
  let V := variance S
  have VP : 0<V := actual_visible_squared_mass_variance_pos S vis
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit S.dynamics δ hd (S.dynamics_gap δ hg)⟩
  obtain ⟨R,RP,RT⟩ := original_compliance_true_nu_tail_envelope S δ hd hg vis
  refine ⟨R,RP,?_⟩
  intro U hU
  have UP : 0<U := (zero_lt_one.trans RP).trans_le hU
  let μ := ν.restrict (Ioi U)
  let f := fun y : ℝ => y-U
  let W := fun t : ℝ => ν.real (Ioi (U+t))
  let H := fun t : ℝ => 2*V*((U+t)^2)⁻¹
  have FN : 0 ≤ᵐ[μ] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact sub_nonneg.mpr hy.le
  have I : Integrable (fun y : ℝ=>y) μ := (original_measured_nu_first_mean S δ hd hg).1.integrableOn
  have FI : Integrable f μ := I.sub (integrable_const U)
  have L := FI.integral_eq_integral_meas_lt FN
  have LW : ∫ y, f y ∂μ = ∫ t in Ioi (0:ℝ),W t := by
    rw [L]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have E : {y : ℝ | t<f y}=Ioi (U+t) := by
      ext y
      change t<y-U ↔ U+t<y
      constructor <;> intro h <;> linarith
    change μ.real {y | t<f y}=W t
    unfold W μ Measure.real
    rw [E,Measure.restrict_apply measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (by linarith [show 0<t from ht]))]
  have BI : IntegrableOn H (Ioi 0) := (inverse_square_shifted U UP).1.const_mul (2*V)
  have HM : ∀ t∈Ioi (0:ℝ), W t≤H t := by
    intro t ht
    exact ((RT (U+t) (hU.trans (by linarith [show 0<t from ht]))).2).trans_eq (div_eq_mul_inv _ _)
  have WM : Measurable W := by
    have A : Antitone (fun t : ℝ=>ν (Ioi (U+t))) := by
      intro t u h
      exact measure_mono (Ioi_subset_Ioi (add_le_add le_rfl h))
    exact A.measurable.ennreal_toReal
  have WI : IntegrableOn W (Ioi 0) := by
    refine BI.mono' WM.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (show 0≤W t from ENNReal.toReal_nonneg)]
    exact HM t ht
  have B := setIntegral_mono_on WI BI measurableSet_Ioi HM
  unfold H at B
  rw [integral_const_mul,(inverse_square_shifted U UP).2] at B
  have VU : U*ν.real (Ioi U)≤2*V/U := by
    have Q := mul_le_mul_of_nonneg_left (RT U hU).2 UP.le
    change U*ν.real (Ioi U)≤U*(2*V/U^2) at Q
    rwa [show U*(2*V/U^2)=2*V/U by field_simp [UP.ne']] at Q
  have IA := integral_sub I (integrable_const U)
  have C : μ.real univ=ν.real (Ioi U) := by simp [μ,Measure.real]
  change (∫ y, f y ∂μ)=_ at IA
  rw [integral_const,C,smul_eq_mul,mul_comm (ν.real _) U,LW] at IA
  change (∫ y : ℝ, y ∂μ) ≤ 4*V/U
  rw [← div_eq_mul_inv] at B
  rw [show 4*V/U = 2*V/U+2*V/U by ring]
  linarith only [B,VU,IA]

#print axioms original_nu_uniform_first_tail
end
end SAQG.Full.Dynamics.MovingShearNuFirstTail
