import Dynamics.OrderPoleExposure
import Dynamics.OrderNuLiteral
import Dynamics.PairExposure

/-! Expose the physical rectangle of positive endpoint load changes,
rather than compare different fixed concentrations or fit a local
kinetic term. The same Mz/(32π²) multiplies all responses. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped ENNReal
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : SFinite ringTime := by unfold ringTime; infer_instance
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability


def complianceExposureKernel (S : SpectralPort ι) (M x a b z : ℝ) : ℝ :=
  M/(32*Real.pi^2)*z*
    (∫ q, literalComplianceRadial S.dynamics (x+q.1+q.2) z ∂exposureMeasure a b)


private theorem complianceExposure_measurable (S : SpectralPort ι) (x z : ℝ) :
    Measurable (fun q : ℝ×ℝ => literalComplianceRadial S.dynamics (x+q.1+q.2) z) := by
  have hG : Measurable (guideF S.dynamics) := by
    unfold guideF guideMom
    apply Measurable.inv
    have h : ∀ L : List (Level ℝ), Measurable (fun l : ℝ =>
        total L (fun j => portWeight S.dynamics j * (l+j.mass^2)⁻¹^1)) := by
      intro L
      induction L with
      | nil => simpa [total] using (measurable_const : Measurable (fun _ : ℝ => (0:ℝ)))
      | cons j L ih =>
        exact (show Measurable (fun l : ℝ => portWeight S.dynamics j*(l+j.mass^2)⁻¹^1) by fun_prop).add ih
    exact h _
  let f := fun p : ((ℝ×ℝ)×ℝ)×ℝ =>
    ((guideF S.dynamics p.2+(x+p.1.1.1+p.1.1.2)+parameterFraction p.1.2*z)^2)⁻¹
  have hF : Measurable f := by unfold f parameterFraction; fun_prop
  exact ((hF.stronglyMeasurable.integral_prod_right' (ν:=ringTime)).integral_prod_right'
    (ν:=parameterMeasure)).measurable



private theorem literal_compliance_bound (S : SpectralPort ι) (c δ z : ℝ) (hc : 0 ≤ c)
    (hd : 0 < δ) (hz : 0 ≤ z) (hg : ∀ i, δ ≤ S.mass i^2) :
    0 ≤ literalComplianceRadial S.dynamics c z ∧ literalComplianceRadial S.dynamics c z ≤ δ⁻¹ := by
  let ν := (guideCDF S.dynamics δ hd (S.dynamics_gap δ hg)).measure
  letI : IsProbabilityMeasure ν := ⟨guide_measure_unit S.dynamics δ hd (S.dynamics_gap δ hg)⟩
  let F := fun r : ℝ×ℝ => (r.2+(c+parameterFraction r.1*z))⁻¹
  have hF : Measurable F := by unfold F parameterFraction; fun_prop
  have hG₀ : δ ≤ guideF S.dynamics 0 := by
    have h := compressedPort_bound S.dynamics 0 0 δ le_rfl le_rfl hd (S.dynamics_gap δ hg)
    have hp : 0 < portResponse S.dynamics 0 := by simpa [compressedPort] using h.1
    have hU : portResponse S.dynamics 0 ≤ δ⁻¹ := by simpa [compressedPort] using h.2
    rw [guideF_matches S.dynamics 0 le_rfl]
    simpa using inv_anti₀ hp hU
  have hy : ∀ᵐ y ∂ν, δ ≤ y := by
    have hI : ∀ᵐ y ∂ν, guideF S.dynamics 0 ≤ y := by
      rw [ae_iff]
      change ν (Ici (guideF S.dynamics 0))ᶜ = 0
      rw [compl_Ici]
      exact guide_measure_open_below S.dynamics δ hd (S.dynamics_gap δ hg)
    exact hI.mono (fun _ h => hG₀.trans h)
  have hf (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
      0 ≤ (∫ y, F (u,y) ∂ν) ∧ (∫ y, F (u,y) ∂ν) ≤ δ⁻¹ := by
    have hv : 0 ≤ parameterFraction u*z :=
      mul_nonneg (mul_nonneg hu.1.le (sub_nonneg.2 hu.2.le)) hz
    have hb (y : ℝ) (hy : δ≤y) : 0 ≤ F (u,y) ∧ F (u,y) ≤ δ⁻¹ := by
      have h : δ ≤ y+(c+parameterFraction u*z) := by linarith
      exact ⟨inv_nonneg.2 (hd.trans_le h).le,inv_anti₀ hd h⟩
    have hi : Integrable (fun y => F (u,y)) ν := by
      refine (integrable_const δ⁻¹).mono' (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [hy] with y hy'
      rw [Real.norm_of_nonneg (hb y hy').1]
      exact (hb y hy').2
    refine ⟨integral_nonneg_of_ae (hy.mono (fun y hy => (hb y hy).1)),?_⟩
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono_ae hi (integrable_const δ⁻¹) (hy.mono (fun y hy => (hb y hy).2))
  have hi : Integrable (fun u => ∫ y, F (u,y) ∂ν) parameterMeasure := by
    refine (integrable_const δ⁻¹).mono' hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [parameter_ae] with u hu
    rw [Real.norm_of_nonneg (hf u hu).1]
    exact (hf u hu).2
  rw [literalComplianceRadial_stieltjes S.dynamics δ c z hd (S.dynamics_gap δ hg) hc hz]
  change 0 ≤ (∫ u, ∫ y, F (u,y) ∂ν ∂parameterMeasure) ∧ _ ≤ _
  refine ⟨integral_nonneg_of_ae (parameter_ae.mono (fun u hu => (hf u hu).1)),?_⟩
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono_ae hi (integrable_const δ⁻¹) (parameter_ae.mono (fun u hu => (hf u hu).2))

private theorem realIntegral_strict_ae {E : Type*} [MeasurableSpace E] (μ : Measure E) [NeZero μ]
    (f g : E → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ᵐ q ∂μ, f q<g q) :
    (∫ q, f q ∂μ)<∫ q, g q ∂μ := by
  have hs : Function.support (fun q => g q-f q) =ᵐ[μ] univ := by
    filter_upwards [h] with q hq
    simp [Function.mem_support,(sub_pos.2 hq).ne']
  have hP := (integral_pos_iff_support_of_nonneg_ae
    (h.mono (fun _ h => (sub_pos.2 h).le)) (hg.sub hf)).2
      (by rw [measure_congr hs]; exact Measure.measure_univ_pos.2 (NeZero.ne μ))
  rw [integral_sub hg hf] at hP
  exact sub_pos.1 hP

theorem actual_exposure_pole_pair_nu_order (S : SpectralPort ι) (hR : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (M x a b δ z : ℝ) (hM : 0 < M)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ) (hz : 0 < z)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    poleExposureKernel S M x a b z < pairKernelZ S.dynamics M x a b z ∧
      pairKernelZ S.dynamics M x a b z < complianceExposureKernel S M x a b z := by
  let μ := exposureMeasure a b
  let f := fun q : ℝ×ℝ => actualPoleRadial S (x+q.1+q.2) z
  let g := loadedExposureResponse S x δ z hd hg
  let k := fun q : ℝ×ℝ => literalComplianceRadial S.dynamics (x+q.1+q.2) z
  letI : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  letI : NeZero μ := ⟨physicalExposureMeasure_ne_zero a b ha hb⟩
  have hr : ∀ᵐ q ∂μ, 0 ≤ x+q.1+q.2 := by
    filter_upwards [exposure_support_inner a b] with q hq
    linarith [hq.1.1,hq.2.1]
  have hfg : ∀ᵐ q ∂μ, f q < g q := by
    filter_upwards [hr] with q hq
    unfold f g loadedExposureResponse
    rw [dite_eq_left hq]
    exact actualPoleRadial_lt_pair S _ δ z hq hd hz hg hs
  have hgk : ∀ᵐ q ∂μ, g q < k q := by
    filter_upwards [hr] with q hq
    unfold k g loadedExposureResponse
    rw [dite_eq_left hq]
    exact actualPairResponse_lt_literal_compliance S hR hs _ δ z hq hd hz hg
  have hgI : Integrable g μ := loaded_exposure_response_integrable S x a b δ z hx hd hg hz.le
  have hfI : Integrable f μ := by
    refine hgI.mono' (poleExposure_measurable S x z).aestronglyMeasurable ?_
    filter_upwards [hfg] with q hq
    have hn : 0 ≤ f q := integral_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    rw [Real.norm_of_nonneg hn]
    exact hq.le
  have hkI : Integrable k μ := by
    refine (integrable_const δ⁻¹).mono' (complianceExposure_measurable S x z).aestronglyMeasurable ?_
    filter_upwards [hr] with q hq
    have hk := literal_compliance_bound S _ δ z hq hd hz.le hg
    rw [Real.norm_of_nonneg hk.1]
    exact hk.2
  have h₁ := realIntegral_strict_ae μ f g hfI hgI hfg
  have h₂ := realIntegral_strict_ae μ g k hgI hkI hgk
  rw [loaded_exposure_response S M x a b δ z hx hd hg hz.le]
  unfold poleExposureKernel complianceExposureKernel
  rw [mul_comm z (M/(32*Real.pi^2))]
  exact ⟨mul_lt_mul_of_pos_left h₁ (by positivity),mul_lt_mul_of_pos_left h₂ (by positivity)⟩

theorem actual_exposure_order_on_physical_gap (S : SpectralPort ι)
    (hs : baseVisibleSpread S) (M x a b δ z : ℝ) (hM : 0 < M)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ) (hz : 0 < z)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    poleExposureKernel S M x a b z < pairKernelZ S.dynamics M x a b z ∧
      pairKernelZ S.dynamics M x a b z < complianceExposureKernel S M x a b z :=
  actual_exposure_pole_pair_nu_order S
    (schurGuideR_positive S (min δ 1) (lt_min hd zero_lt_one) (min_le_right _ _)
      (fun i => (min_le_left _ _).trans (hg i))) hs M x a b δ z hM hx ha hb hd hz hg

theorem actual_exposure_displacements_order (S : SpectralPort ι)
    (hs : baseVisibleSpread S) (M x a b δ z : ℝ) (hM : 0 < M)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ) (hz : 0 < z)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    (complianceExposureKernel S M x a b z)⁻¹ < (pairKernelZ S.dynamics M x a b z)⁻¹ ∧
      (pairKernelZ S.dynamics M x a b z)⁻¹ < (poleExposureKernel S M x a b z)⁻¹ := by
  obtain ⟨hL,hR⟩ := actual_exposure_order_on_physical_gap S hs M x a b δ z hM hx ha hb hd hz hg
  have hP := actual_exposure_pole_pos S hs M x a b δ z hM hx ha hb hd hz hg
  have hPair := hP.trans hL
  have hNu := hPair.trans hR
  exact ⟨(inv_lt_inv₀ hNu hPair).2 hR,(inv_lt_inv₀ hPair hP).2 hL⟩

#print axioms actual_exposure_displacements_order
#print axioms actual_exposure_order_on_physical_gap
#print axioms actual_exposure_pole_pair_nu_order
end SAQG.Full.Dynamics
