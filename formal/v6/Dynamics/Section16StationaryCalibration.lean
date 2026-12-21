import Dynamics.Section16PoleMeasure
import Dynamics.Section16PoleCalibration
import Dynamics.Section16IntegratedOrder

/-! For the same actual positive continuum measure, the stationary
record action is the original §16 measured spacelike response,
including the exact work normalization. -/
namespace SAQG.Full.Dynamics.Section16StationaryCalibration
open Set Filter MeasureTheory SAQG.Quantum
open Section16PoleCalibration Section16IntegratedOrder Section16PoleMeasure
open Section16StaticIntegral
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1250000

local instance : IsProbabilityMeasure parameterMeasure := parameter_probability
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem collective_real_feynman_response (S : SpectralPort ι) (δ x a b z : ℝ)
    (hd : 0<δ) (hz : 0≤z) (hg : ∀ i, δ≤S.mass i^2) :
    (actualPoleMeasure S x a b δ hd hg).response z =
      ∫ u, ∫ y, (y+parameterFraction u*z)⁻¹ ∂axialGapMeasure S x a b ∂parameterMeasure := by
  let μ := axialGapMeasure S x a b
  let P := actualPoleMeasure S x a b δ hd hg
  let F := fun p : ℝ×ℝ=>(p.1+parameterFraction p.2*z)⁻¹
  have hf : Measurable F := by unfold F parameterFraction; fun_prop
  have hμ : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have H : ∀ᵐ p ∂μ.prod parameterMeasure, δ≤p.1+parameterFraction p.2*z := by
    have A := (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=parameterMeasure)).ae
      (axialGapMeasure_gap S x a b δ hg)
    have B := (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=parameterMeasure)).ae parameter_ae
    filter_upwards [A.and B] with p hp
    exact le_add_of_le_of_nonneg hp.1 (mul_nonneg (mul_nonneg hp.2.1.le (sub_nonneg.mpr hp.2.2.le)) hz)
  have hF₀ : 0≤ᵐ[μ.prod parameterMeasure] F :=
    H.mono (fun p hh=>inv_nonneg.mpr (hd.le.trans hh))
  have hF : Integrable F (μ.prod parameterMeasure) := by
    refine (integrable_const δ⁻¹).mono' hf.aestronglyMeasurable ?_
    filter_upwards [H] with p hp
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hd.le.trans hp))]
    exact inv_anti₀ hd hp
  have hR : 0≤ᵐ[P.mu] (fun s=>s/(s+z)) := P.gap.mono (fun s hS=>by
    have H : 0<s := P.gap_pos.trans_le hS
    exact div_nonneg H.le (add_nonneg H.le hz))
  change (∫ s, s/(s+z) ∂P.mu)=∫ u, ∫ y, F (y,u) ∂μ ∂parameterMeasure
  have hRM : Measurable (fun s : ℝ=>s/(s+z)) := by fun_prop
  rw [← integral_prod_symm F hF,
    integral_eq_lintegral_of_nonneg_ae hR hRM.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hF₀ hf.aestronglyMeasurable]
  congr 1
  have hOF : Measurable (fun a=>ENNReal.ofReal (F a)) := ENNReal.measurable_ofReal.comp hf
  rw [show P.mu=poleMeasure μ δ from rfl,
    pole_measure_probe_lintegral μ δ z hd hz (axialGapMeasure_gap S x a b δ hg),
    lintegral_prod _ hOF.aemeasurable]

theorem collective_response_matches_static_tail (S : SpectralPort ι) (δ x a b z : ℝ)
    (hd : 0<δ) (hz : 0≤z) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hg : ∀ i, δ≤S.mass i^2) :
    (actualPoleMeasure S x a b δ hd hg).response z =
      ∫ u, poleTail S x a b (parameterFraction u*z) ∂parameterMeasure := by
  rw [collective_real_feynman_response S δ x a b z hd hz hg]
  apply integral_congr_ae
  filter_upwards [parameter_ae] with u hu
  have hV : 0≤parameterFraction u*z :=
    mul_nonneg (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)) hz
  exact original_collective_reciprocal_is_static_tail S x a b δ _ hx ha hb hd hV hg

theorem exact_original_collective_held_action (S : SpectralPort ι) (M δ x a b z h : ℝ)
    (hd : 0<δ) (hz : 0≤z) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hg : ∀ i, δ≤S.mass i^2) :
    let P := actualPoleMeasure S x a b δ hd hg
    (M/(32*Real.pi^2))*P.action z h (transverseAt z h)=poleKernelOriginal S M x a b z*h^2 := by
  intro P
  rw [optimal_action P z h hz,
    show P.response z=∫ u, poleTail S x a b (parameterFraction u*z) ∂parameterMeasure from
      collective_response_matches_static_tail S δ x a b z hd hz hx ha hb hg]
  unfold poleKernelOriginal
  ring

theorem exact_original_collective_static_strength (S : SpectralPort ι) (M δ x a b : ℝ)
    (hd : 0<δ) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hg : ∀ i, δ≤S.mass i^2) :
    (M/(32*Real.pi^2))*(actualPoleMeasure S x a b δ hd hg).response 0 =
      M*guideWorkJ S.dynamics x a b/(4*Real.pi) := by
  rw [collective_response_matches_static_tail S δ x a b 0 hd le_rfl hx ha hb hg]
  simp only [mul_zero,integral_const,probReal_univ,one_smul]
  rw [literal_pole_tail_equals_common_shift S x a b δ 0 1 hx ha hb hd le_rfl hg]
  exact literal_pole_static_inertia S M x a b δ 1 hx ha hb hd hg

theorem original_collective_inertia_mass_eq_guide (S : SpectralPort ι) (M δ x a b : ℝ)
    (hd : 0<δ) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hg : ∀ i, δ≤S.mass i^2) :
    (M/(32*Real.pi^2))*(actualPoleMeasure S x a b δ hd hg).mu.real univ =
      M*guideWorkJ S.dynamics x a b/(4*Real.pi) := by
  let P := actualPoleMeasure S x a b δ hd hg
  have H : P.response 0=P.mu.real univ := by
    unfold PositiveShearMeasure.response
    have HE : (∫ s, s/(s+0) ∂P.mu)=∫ _ : ℝ, (1:ℝ) ∂P.mu := by
      apply integral_congr_ae
      filter_upwards [P.gap] with s hs
      rw [add_zero,div_self (P.gap_pos.trans_le hs).ne']
    rw [HE,integral_const,smul_eq_mul,mul_one]
  rw [← show P.response 0=(actualPoleMeasure S x a b δ hd hg).mu.real univ from H]
  exact exact_original_collective_static_strength S M δ x a b hd hx ha hb hg

#print axioms collective_real_feynman_response
#print axioms exact_original_collective_held_action
#print axioms exact_original_collective_static_strength
#print axioms original_collective_inertia_mass_eq_guide
end
end SAQG.Full.Dynamics.Section16StationaryCalibration
