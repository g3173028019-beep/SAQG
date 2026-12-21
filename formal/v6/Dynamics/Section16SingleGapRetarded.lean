import Dynamics.Section16StationaryCalibration
import Dynamics.Section16ComplianceSlope
import Release.ReleasedAnalyticIdentity

/-! For one genuinely visible original port gap, equality of the
two actual spacelike responses extends to their common holomorphic
retarded domain. No identification of a generic multi-gap pole
spectrum with the static-compliance construction is asserted. -/
namespace SAQG.Full.Dynamics.Section16SingleGapRetarded
open MeasureTheory Set Filter SAQG.Quantum
open Section16PoleMeasure Section16StationaryCalibration Section16IntegratedOrder
open Section16ComplianceSlope Section16SpacelikeTaylor
open SAQG.Release.MeasuredTimelike SAQG.Release.ReleasedAnalyticIdentity
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 1250000
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

private theorem feynman_positivePole_response (ν : Measure ℝ) [IsFiniteMeasure ν]
    (δ z : ℝ) (hd : 0<δ) (hz : 0≤z) (hg : ∀ᵐ y ∂ν, δ≤y) :
    (positivePoleMeasure ν δ hd hg).response z=averagedResponse ν z := by
  let P := positivePoleMeasure ν δ hd hg
  let F := fun p : ℝ×ℝ=>(p.1+parameterFraction p.2*z)⁻¹
  have hf : Measurable F := by unfold F parameterFraction; fun_prop
  have H : ∀ᵐ p ∂ν.prod parameterMeasure, δ≤p.1+parameterFraction p.2*z := by
    have A := (Measure.quasiMeasurePreserving_fst (μ:=ν) (ν:=parameterMeasure)).ae hg
    have B := (Measure.quasiMeasurePreserving_snd (μ:=ν) (ν:=parameterMeasure)).ae parameter_ae
    filter_upwards [A.and B] with p hp
    exact le_add_of_le_of_nonneg hp.1 (mul_nonneg (mul_nonneg hp.2.1.le (sub_nonneg.mpr hp.2.2.le)) hz)
  have hF₀ : 0≤ᵐ[ν.prod parameterMeasure] F :=
    H.mono (fun p hh=>inv_nonneg.mpr (hd.le.trans hh))
  have hF : Integrable F (ν.prod parameterMeasure) := by
    refine (integrable_const δ⁻¹).mono' hf.aestronglyMeasurable ?_
    filter_upwards [H] with p hp
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hd.le.trans hp))]
    exact inv_anti₀ hd hp
  have hR : 0≤ᵐ[P.mu] (fun s=>s/(s+z)) := P.gap.mono (fun s hS=>by
    have H : 0<s := P.gap_pos.trans_le hS
    exact div_nonneg H.le (add_nonneg H.le hz))
  change (∫ s, s/(s+z) ∂P.mu)=∫ u, ∫ y, F (y,u) ∂ν ∂parameterMeasure
  have hRM : Measurable (fun s : ℝ=>s/(s+z)) := by fun_prop
  rw [← integral_prod_symm F hF,
    integral_eq_lintegral_of_nonneg_ae hR hRM.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hF₀ hf.aestronglyMeasurable]
  congr 1
  have hOF : Measurable (fun a=>ENNReal.ofReal (F a)) := ENNReal.measurable_ofReal.comp hf
  rw [show P.mu=poleMeasure ν δ from rfl,
    pole_measure_probe_lintegral ν δ z hd hz hg,lintegral_prod _ hOF.aemeasurable]

private theorem clamped_of_real_same_response (P : PositiveShearMeasure) (M z : ℝ) :
    clampedComplex P M (z:ℂ)=((M/(32*Real.pi^2)*z*P.response z:ℝ):ℂ) := by
  unfold clampedComplex PositiveShearMeasure.response
  simp only [integral_const_mul]
  push_cast
  rw [← integral_complex_ofReal]
  have hI : (∫ y : ℝ, (y:ℂ)/((y:ℂ)+(z:ℂ)) ∂P.mu) =
      ∫ y : ℝ, ((y/(y+z):ℝ):ℂ) ∂P.mu := by
    apply integral_congr_ae
    exact ae_of_all _ (fun y=>by push_cast; rfl)
  rw [hI]
  ring

private theorem retarded_open : IsOpen retardedDomain :=
  (isOpen_lt continuous_const Complex.continuous_re).union
    (isOpen_lt Complex.continuous_im continuous_const)

private theorem retarded_connected : IsPreconnected retardedDomain := by
  apply IsPreconnected.union (1-Complex.I)
  · norm_num [Complex.sub_re]
  · norm_num [Complex.sub_im]
  · exact (convex_halfSpace_gt (Complex.reCLM.toLinearMap.isLinear) (0:ℝ)).isPreconnected
  · exact (convex_halfSpace_lt (Complex.imCLM.toLinearMap.isLinear) (0:ℝ)).isPreconnected

theorem clamped_retarded_equality_from_positive_axis (P Q : PositiveShearMeasure) (M : ℝ)
    (h : ∀ x : ℝ, 0<x → clampedComplex P M (x:ℂ)=clampedComplex Q M (x:ℂ)) :
    EqOn (clampedComplex P M) (clampedComplex Q M) retardedDomain := by
  have hC : (1:ℂ) ∈ closure ({z | clampedComplex P M z=clampedComplex Q M z} \ {(1:ℂ)}) := by
    have H : (1:ℝ) ∈ closure (Ioi (1:ℝ)) := by rw [closure_Ioi]; exact self_mem_Ici
    have H' : Complex.ofReal 1 ∈ closure (Complex.ofReal '' Ioi (1:ℝ)) :=
      image_closure_subset_closure_image Complex.continuous_ofReal (mem_image_of_mem _ H)
    apply closure_mono _ (show (1:ℂ) ∈ closure (Complex.ofReal '' Ioi (1:ℝ)) by simpa using H')
    rintro z ⟨x,hx,rfl⟩
    have hx₀ : 0<x := zero_lt_one.trans hx
    exact ⟨h x hx₀,fun heq=>(ne_of_gt hx) (by exact_mod_cast (show (x:ℂ)=1 from heq))⟩
  have hP := retarded_open.analyticOn_iff_analyticOnNhd.1 (clampedComplex_retarded_analytic P M)
  have hQ := retarded_open.analyticOn_iff_analyticOnNhd.1 (clampedComplex_retarded_analytic Q M)
  exact hP.eqOn_of_preconnected_of_mem_closure hQ retarded_connected (Or.inl (by norm_num)) hC

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem actual_comp_shifted_gap (S : SpectralPort ι) (δ x a b : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hx : 0≤x) :
    ∀ᵐ y ∂shiftedCompGuide S δ x a b hd hg, δ≤y := by
  unfold shiftedCompGuide
  rw [ae_map_iff (by fun_prop : AEMeasurable (fun y : ℝ=>x+y) _) measurableSet_Ici]
  exact (DoubleArm.doubleGuideMeasure_gap S.dynamics a b δ hd (S.dynamics_gap δ hg)).mono
    (fun y hy=>hy.trans (le_add_of_nonneg_left hx))

theorem original_one_visible_gap_retarded_equality (S : SpectralPort ι) (M δ x a b m₀ : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b)
    (hm₀ : ∀ i, S.w i≠0 → S.mass i^2=m₀) :
    let P := actualPoleMeasure S x a b δ hd hg
    let ν := shiftedCompGuide S δ x a b hd hg
    ∃ Q : PositiveShearMeasure, Q.mu=poleMeasure ν δ ∧
      EqOn (clampedComplex P M) (clampedComplex Q M) retardedDomain := by
  intro P ν
  let _ : IsFiniteMeasure (complianceGuide S δ a b hd hg) :=
    DoubleArm.doubleGuideMeasure_finite S.dynamics a b δ hd (S.dynamics_gap δ hg)
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hG : ∀ᵐ y ∂ν, δ≤y := actual_comp_shifted_gap S δ x a b hd hg hx
  let Q := positivePoleMeasure ν δ hd hG
  refine ⟨Q,rfl,clamped_retarded_equality_from_positive_axis P Q M ?_⟩
  intro z hz
  rw [clamped_of_real_same_response P M z,clamped_of_real_same_response Q M z]
  congr 1
  have hP : M/(32*Real.pi^2)*z*P.response z=poleKernelOriginal S M x a b z := by
    rw [show P.response z=∫ u, poleTail S x a b (parameterFraction u*z) ∂parameterMeasure from
      collective_response_matches_static_tail S δ x a b z hd hz.le hx ha hb hg]
    unfold poleKernelOriginal
    ring
  have hQ : M/(32*Real.pi^2)*z*Q.response z=compKernelOriginal S M x a b z := by
    rw [show Q.response z=averagedResponse ν z from feynman_positivePole_response ν δ z hd hz.le hG]
    have H := complianceResponse_is_original S M δ x a b z hd hg hx ha hb hz.le
    unfold complianceResponse at H
    convert H using 1
    unfold ν
    ring
  rw [hP,hQ,one_visible_gap_euclidean_equal S M x a b z m₀ hx ha hb hz.le hm₀]

#print axioms clamped_retarded_equality_from_positive_axis
#print axioms original_one_visible_gap_retarded_equality
end
end SAQG.Full.Dynamics.Section16SingleGapRetarded
