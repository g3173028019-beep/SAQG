import Dynamics.MovingShearNuBase
import Dynamics.Section16PoleDensityMeasure
import Dynamics.StaticGuide
import Dynamics.MixedPairResidue
import Release.MeasuredAllTimelike

/-! Original signed spectral probe and exact common static-F
cancellation on the same independently loaded spectra. -/
namespace SAQG.Full.Dynamics.MovingShearUVMeasuredDifference
open SAQG.Quantum MeasureTheory Set Filter
open SAQG.Release.MeasuredAllTimelike
open Section16PoleMeasure Section16PoleDensityMeasure MovingShearNuBase
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 650000

variable {ι : Type*} [Fintype ι]

def exposureGap (x : ℝ) (r : (ℝ×ℝ)×ℝ) : ℝ := r.2+(x+r.1.1+r.1.2)

theorem exposureGap_measurable (x : ℝ) : Measurable (exposureGap x) := by
  unfold exposureGap
  fun_prop

def originalComplianceGaps (S : SpectralPort ι) (x a b δ : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) : Measure ℝ :=
  ((exposureMeasure a b).prod (actualNu S δ hd hg)).map (exposureGap x)

theorem originalComplianceGaps_finite (S : SpectralPort ι) (x a b δ : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    IsFiniteMeasure (originalComplianceGaps S x a b δ hd hg) := by
  have h : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  have p : IsProbabilityMeasure (actualNu S δ hd hg) :=
    ⟨guide_measure_unit S.dynamics δ hd (S.dynamics_gap δ hg)⟩
  unfold originalComplianceGaps
  infer_instance

theorem original_compliance_gaps_floor (S : SpectralPort ι) (x a b δ : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    ∀ᵐ y ∂originalComplianceGaps S x a b δ hd hg, guideF S.dynamics 0+x≤y := by
  let ν := actualNu S δ hd hg
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit S.dynamics δ hd (S.dynamics_gap δ hg)⟩
  have M : MeasurableSet {y : ℝ | guideF S.dynamics 0+x≤y} := measurableSet_Ici
  have M' : MeasurableSet {q : (ℝ×ℝ)×ℝ | guideF S.dynamics 0+x≤exposureGap x q} :=
    measurableSet_le measurable_const (exposureGap_measurable x)
  unfold originalComplianceGaps
  rw [ae_map_iff (exposureGap_measurable x).aemeasurable M,Measure.ae_prod_iff_ae_ae M']
  filter_upwards [exposure_support_inner a b] with r hr
  filter_upwards [original_nu_ae_occupied S δ hd hg] with y hy
  unfold exposureGap
  linarith [hr.1.1,hr.2.1]

theorem compliance_delta_floor (S : SpectralPort ι) (δ : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) : δ≤guideF S.dynamics 0 := by
  have H := compressedPort_bound S.dynamics 0 0 δ le_rfl le_rfl hd (S.dynamics_gap δ hg)
  have P : 0<portResponse S.dynamics 0 := by simpa [compressedPort] using H.1
  have Q : portResponse S.dynamics 0≤δ⁻¹ := by simpa [compressedPort] using H.2
  rw [guideF_matches S.dynamics 0 le_rfl]
  simpa only [inv_inv] using inv_anti₀ P Q

theorem original_compliance_gaps_delta (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0≤x) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    ∀ᵐ y ∂originalComplianceGaps S x a b δ hd hg, δ≤y := by
  have e := compliance_delta_floor S δ hd hg
  exact (original_compliance_gaps_floor S x a b δ hd hg).mono fun y hy => by linarith

theorem original_compliance_measure_mass_eq_guide (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    (poleMeasure (originalComplianceGaps S x a b δ hd hg) δ).real univ =
      8*Real.pi*guideWorkJ S.dynamics x a b := by
  let ν := actualNu S δ hd hg
  let ω := originalComplianceGaps S x a b δ hd hg
  let E := exposureMeasure a b
  let _ : IsFiniteMeasure E := by unfold E exposureMeasure; infer_instance
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit S.dynamics δ hd (S.dynamics_gap δ hg)⟩
  let _ : IsFiniteMeasure ω := originalComplianceGaps_finite S x a b δ hd hg
  have A := original_compliance_gaps_delta S x a b δ hx hd hg
  have Hm : Measurable (fun y : ℝ=>y⁻¹) := measurable_id.inv
  have Hn : ∀ᵐ y ∂ω, 0≤(y:ℝ)⁻¹ := A.mono fun _ hy => inv_nonneg.mpr (hd.le.trans hy)
  have HI : Integrable (fun y : ℝ=>y⁻¹) ω := by
    refine (integrable_const δ⁻¹).mono' Hm.aestronglyMeasurable ?_
    filter_upwards [A] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hd.le.trans hy))]
    exact inv_anti₀ hd hy
  have Hi' : Integrable (fun p => (exposureGap x p)⁻¹) (E.prod ν) :=
    (integrable_map_measure Hm.aestronglyMeasurable
      (exposureGap_measurable x).aemeasurable).1 HI
  change (poleMeasure ω δ univ).toReal=_
  rw [pole_measure_total_mass ω δ A,← integral_eq_lintegral_of_nonneg_ae Hn Hm.aestronglyMeasurable]
  change (∫ y : ℝ, y⁻¹ ∂Measure.map (exposureGap x) (E.prod ν))=_
  rw [integral_map (exposureGap_measurable x).aemeasurable Hm.aestronglyMeasurable,integral_prod _ Hi']
  exact (static_guide_full_stieltjes S.dynamics x a b δ hx ha hb hd
    (S.dynamics_gap δ hg)).symm

variable [DecidableEq ι]

def originalSignedShear (S : SpectralPort ι) (x a b δ : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (s : ℝ) : ℝ :=
  ((actualClampedDensityENNReal S x a b s).toReal-
    (mixedDensity (originalComplianceGaps S x a b δ hd hg) s).toReal)/2

theorem density_mass_certificate (μ : Measure ℝ) [IsFiniteMeasure μ]
    (D : ℝ→ℝ≥0∞) (dm : Measurable D) (r : μ=volume.withDensity D) :
    Integrable (fun s => (D s).toReal) ∧ (∫ s, (D s).toReal)=μ.real univ := by
  have e : (∫⁻ s, D s)=μ univ := by rw [r,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have ft : (∫⁻ s, D s)≠∞ := e.trans_ne (measure_ne_top μ univ)
  exact ⟨integrable_toReal_of_lintegral_ne_top dm.aemeasurable ft,
    by rw [integral_toReal dm.aemeasurable (ae_lt_top dm ft),e]; rfl⟩

theorem original_signed_shear_integrable_and_zero_static (S : SpectralPort ι)
    (x a b δ : ℝ) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    Integrable (originalSignedShear S x a b δ hd hg) ∧
      (∫ s, originalSignedShear S x a b δ hd hg s)=0 := by
  let ν := originalComplianceGaps S x a b δ hd hg
  let P := mixedExposureShearMeasure S x a b δ hx hd hg
  let _ : IsFiniteMeasure P.mu := P.finite
  let _ : IsFiniteMeasure ν := originalComplianceGaps_finite S x a b δ hd hg
  let A := original_compliance_gaps_delta S x a b δ hx hd hg
  let _ : IsFiniteMeasure (poleMeasure ν δ) := (positivePoleMeasure ν δ hd A).finite
  have p := density_mass_certificate P.mu (actualClampedDensityENNReal S x a b)
    (actualClampedDensity_measurable S x a b) (actual_mixed_measure_density S x a b δ hx hd hg)
  have n := density_mass_certificate (poleMeasure ν δ) (mixedDensity ν)
    singleDensity_joint_measurable.lintegral_prod_left' (pole_measure_is_mixed_density ν δ hd A)
  have F : P.mu.real univ=(poleMeasure ν δ).real univ :=
    (mixed_exposure_mass_eq_guide S x a b δ hx ha hb hd hg).trans
      (original_compliance_measure_mass_eq_guide S x a b δ hx ha hb hd hg).symm
  unfold originalSignedShear
  exact ⟨(p.1.sub n.1).div_const 2,by rw [integral_div,integral_sub p.1 n.1,p.2,n.2,F,sub_self,zero_div]⟩

omit [DecidableEq ι] in
theorem original_compliance_density_quiet (S : SpectralPort ι)
    (x a b δ s : ℝ) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2)
    (hs : s≤4*(guideF S.dynamics 0+x)) :
    mixedDensity (originalComplianceGaps S x a b δ hd hg) s=0 := by
  unfold mixedDensity
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [original_compliance_gaps_floor S x a b δ hd hg] with y hy
  unfold singleDensity
  exact ite_eq_right (show ¬4*y<s from by linarith)

theorem original_signed_shear_nonneg_below_compliance_edge (S : SpectralPort ι)
    (x a b δ s : ℝ) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2)
    (hs : s≤4*(guideF S.dynamics 0+x)) :
    0≤originalSignedShear S x a b δ hd hg s := by
  unfold originalSignedShear
  rw [original_compliance_density_quiet S x a b δ s hd hg hs,
    ENNReal.toReal_zero,sub_zero]
  exact div_nonneg ENNReal.toReal_nonneg (by norm_num)

theorem original_signed_shear_zero_nonpositive (S : SpectralPort ι)
    (x a b δ s : ℝ) (hx : 0≤x) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2)
    (hs : s≤0) : originalSignedShear S x a b δ hd hg s=0 := by
  have P : actualClampedDensityENNReal S x a b s=0 := by
    unfold actualClampedDensityENNReal
    apply lintegral_eq_zero_of_ae_eq_zero
    apply ae_of_all _
    intro q
    unfold physicalPairDensity
    dsimp only
    exact ite_eq_right (not_lt_of_ge (hs.trans (sq_nonneg _)))
  have E := compliance_delta_floor S δ hd hg
  have Q := original_compliance_density_quiet S x a b δ s hd hg
    (show s≤4*(guideF S.dynamics 0+x) by linarith)
  unfold originalSignedShear
  rw [P,Q,ENNReal.toReal_zero,sub_zero,zero_div]

theorem original_signed_shear_locally_weighted_integrable (S : SpectralPort ι)
    (x a b δ R : ℝ) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    IntegrableOn (fun s => s*originalSignedShear S x a b δ hd hg s) (Iic R) := by
  let ν := originalComplianceGaps S x a b δ hd hg
  let g := originalSignedShear S x a b δ hd hg
  let _ : IsFiniteMeasure ν := originalComplianceGaps_finite S x a b δ hd hg
  have M : Measurable (mixedDensity ν) := singleDensity_joint_measurable.lintegral_prod_left'
  have Mg : Measurable g := ((actualClampedDensity_measurable S x a b).ennreal_toReal.sub
    M.ennreal_toReal).div_const 2
  have I : Integrable g := (original_signed_shear_integrable_and_zero_static S x a b δ hx ha hb hd hg).1
  refine (I.norm.const_mul (max 0 R)).integrableOn.mono'
    (measurable_id.mul Mg).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
  by_cases t : 0<s
  · rw [norm_mul, Real.norm_of_nonneg t.le]
    exact mul_le_mul_of_nonneg_right (hs.trans (le_max_right _ _)) (norm_nonneg _)
  · have Z : g s=0 := original_signed_shear_zero_nonpositive S x a b δ s hx hd hg (le_of_not_gt t)
    change ‖s*g s‖≤max 0 R*‖g s‖
    simp [Z]

#print axioms originalComplianceGaps_finite
#print axioms original_compliance_gaps_floor
#print axioms original_compliance_measure_mass_eq_guide
#print axioms density_mass_certificate
#print axioms original_signed_shear_integrable_and_zero_static
#print axioms original_compliance_density_quiet
#print axioms original_signed_shear_nonneg_below_compliance_edge
#print axioms original_signed_shear_zero_nonpositive
#print axioms original_signed_shear_locally_weighted_integrable
end
end SAQG.Full.Dynamics.MovingShearUVMeasuredDifference
