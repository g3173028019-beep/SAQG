import Dynamics.Section31ComplianceWindowKernel
import Dynamics.Section31StationPairIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! Original §31 station comparison, lines 8608–8645. The actual
guideCDF/lower-lip experiment is Bochner-integrable on the largest
preparation, even when the rest of that preparation is bright. Only
after localization to the isolated station rectangle is darkness used. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum Section16Reciprocal LowestLoadedRayleigh
open Set MeasureTheory Filter
noncomputable section
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι]

def stationComplianceGuide (S : SpectralPort ι) (δ : ℝ)
    (hd : 0<δ) (hg : ∀ i,δ≤S.mass i^2) : Measure ℝ :=
  (guideCDF S.dynamics δ hd (S.dynamics_gap δ hg)).measure

def stationActualComplianceProfile (S : SpectralPort ι) (x s δ : ℝ)
    (hd : 0<δ) (hg : ∀ i,δ≤S.mass i^2) (q : ℝ×ℝ) : ℝ :=
  ∫ y,lowerLipStrength s (y+x+q.1+q.2) ∂stationComplianceGuide S δ hd hg

def stationActualComplianceCut (S : SpectralPort ι) (x s δ : ℝ)
    (hd : 0<δ) (hg : ∀ i,δ≤S.mass i^2) (a b : ℝ) : ℝ :=
  ∫ q,stationActualComplianceProfile S x s δ hd hg q ∂exposureMeasure a b

private theorem lipNorm (s y : ℝ) : ‖lowerLipStrength s y‖=lowerLipStrength s y :=
  Real.norm_eq_abs _ ▸ abs_of_nonneg (lowerLipStrength_nonneg s y)

private theorem exposure_station_restrict (a b : ℝ) :
    exposureMeasure a b=(volume.prod volume).restrict (stationArea a b) := by
  unfold exposureMeasure stationArea
  rw [Measure.prod_restrict]

/-- Take the edge-singular station first, at a fixed basal mass. The
majorant is uniform in the basal mass and in the first station. -/
private theorem compliance_load_bound (s c a b : ℝ) (hs : 0<s) (hb : 0≤b) :
    Integrable (fun q : ℝ×ℝ=>lowerLipStrength s (c+q.1+q.2)) (exposureMeasure a b) ∧
    (∫ q,lowerLipStrength s (c+q.1+q.2) ∂exposureMeasure a b) ≤
      (volume.restrict (Ioc (0:ℝ) a)).real univ*Real.sqrt (s*b) := by
  let A : Measure ℝ := volume.restrict (Ioc (0:ℝ) a)
  let B : Measure ℝ := volume.restrict (Ioc (0:ℝ) b)
  let f := fun q : ℝ×ℝ=>lowerLipStrength s (c+q.1+q.2)
  let C := Real.sqrt (s*b)
  have hf : Measurable f :=
    (lowerLipStrength_measurable s).comp (by fun_prop)
  have inner (u : ℝ) : Integrable (fun v=>f (u,v)) B ∧ (∫ v,f (u,v) ∂B)≤C :=
    actual_compliance_one_station_bound s (c+u) b hs hb
  have hNon (u : ℝ) : 0≤∫ v,‖f (u,v)‖ ∂B := integral_nonneg fun _=>norm_nonneg _
  have hInner : Integrable (fun u=>∫ v,‖f (u,v)‖ ∂B) A := by
    apply (integrable_const C).mono'
    · exact (hf.stronglyMeasurable.norm.integral_prod_right' (ν:=B)).aestronglyMeasurable
    · filter_upwards with u
      rw [Real.norm_eq_abs,abs_of_nonneg (hNon u)]
      simpa only [f,lipNorm] using (inner u).2
  have hI : Integrable f (A.prod B) :=
    (integrable_prod_iff hf.aestronglyMeasurable).2
      ⟨ae_of_all _ (fun u=>(inner u).1),hInner⟩
  refine ⟨hI,?_⟩
  change (∫ q,f q ∂(A.prod B))≤A.real univ*C
  rw [integral_prod f hI]
  calc
    _ ≤ ∫ _u,C ∂A :=
      integral_mono hI.integral_prod_left (integrable_const _) (fun u=>(inner u).2)
    _ = _ := by rw [integral_const,smul_eq_mul]

/-- Joint Bochner finiteness for the actual held compliance response.
The guide may have its threshold atom, and no whole-run dark assumption
is used. Measure-integrability is proved before invoking Fubini. -/
theorem actual_station_compliance_full_integrable
    (S : SpectralPort ι) (x s δ a b : ℝ)
    (hd : 0<δ) (hg : ∀ i,δ≤S.mass i^2) (hs : 0<s) (hb : 0≤b) :
    Integrable
      (fun r : (ℝ×ℝ)×ℝ=>lowerLipStrength s (r.2+x+r.1.1+r.1.2))
      ((exposureMeasure a b).prod (stationComplianceGuide S δ hd hg)) := by
  let E := exposureMeasure a b
  let ν := stationComplianceGuide S δ hd hg
  let _ : IsFiniteMeasure E := by unfold E exposureMeasure; infer_instance
  let _ : IsProbabilityMeasure ν :=
    ⟨guide_measure_unit S.dynamics δ hd (S.dynamics_gap δ hg)⟩
  let f := fun r : (ℝ×ℝ)×ℝ=>lowerLipStrength s (r.2+x+r.1.1+r.1.2)
  let C := (volume.restrict (Ioc (0:ℝ) a)).real univ*Real.sqrt (s*b)
  have hf : Measurable f := (lowerLipStrength_measurable s).comp (by fun_prop)
  have inner (y : ℝ) : Integrable (fun q=>f (q,y)) E ∧
      (∫ q,f (q,y) ∂E)≤C := compliance_load_bound s (y+x) a b hs hb
  have hNon (y : ℝ) : 0≤∫ q,‖f (q,y)‖ ∂E := integral_nonneg fun _=>norm_nonneg _
  change Integrable f (E.prod ν)
  apply (integrable_prod_iff' hf.aestronglyMeasurable).2
  constructor
  · exact ae_of_all _ (fun y=>(inner y).1)
  · apply (integrable_const C).mono'
    · exact (hf.stronglyMeasurable.norm.integral_prod_left' (μ:=E)).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs,abs_of_nonneg (hNon y)]
      simpa only [f,lipNorm] using (inner y).2

theorem actual_station_compliance_profile_integrable
    (S : SpectralPort ι) (x s δ a b : ℝ)
    (hd : 0<δ) (hg : ∀ i,δ≤S.mass i^2) (hs : 0<s) (hb : 0≤b) :
    IntegrableOn (stationActualComplianceProfile S x s δ hd hg)
      (stationArea a b) (volume.prod volume) := by
  change Integrable _ ((volume.prod volume).restrict (stationArea a b))
  rw [←exposure_station_restrict]
  let ν := stationComplianceGuide S δ hd hg
  let _ : IsProbabilityMeasure ν :=
    ⟨guide_measure_unit S.dynamics δ hd (S.dynamics_gap δ hg)⟩
  exact (actual_station_compliance_full_integrable S x s δ a b hd hg hs hb).integral_prod_left

theorem actual_station_compliance_profile_dark
    (S : SpectralPort ι) (x s δ : ℝ) (hd : 0<δ) (hg : ∀ i,δ≤S.mass i^2)
    (q : ℝ×ℝ) (hs : s<4*((S.T 0)⁻¹+(x+q.1+q.2))) :
    stationActualComplianceProfile S x s δ hd hg q=0 := by
  let ν := stationComplianceGuide S δ hd hg
  have h0 : ∀ᵐ y ∂ν, (S.T 0)⁻¹≤y := by
    rw [show (S.T 0)⁻¹=guideF S.dynamics 0 by
      rw [guideF_matches S.dynamics 0 le_rfl,S.dynamics_T],ae_iff]
    change ν (Ici (guideF S.dynamics 0))ᶜ=0
    rw [compl_Ici]
    exact guide_measure_open_below S.dynamics δ hd (S.dynamics_gap δ hg)
  change (∫ y,lowerLipStrength s (y+x+q.1+q.2) ∂ν)=0
  rw [← (integral_zero (μ:=ν) (G:=ℝ))]
  apply integral_congr_ae
  filter_upwards [h0] with y hy
  exact ite_eq_right (by linarith only [hy,hs])

variable [DecidableEq ι] [Nonempty ι]

/-- Four actual, nested held lower-lip measurements. The window is
required only on the difference rectangle, not on any full run. -/
theorem original_four_station_compliance_cut_zero
    (S : SpectralPort ι) (B : BaseFirstTwo S) (x s δ a₀ a₁ b₀ b₁ : ℝ)
    (hd : 0<δ) (hg : ∀ i,δ≤S.mass i^2) (hs : 0<s)
    (A₀ : 0≤a₀) (B₀ : 0≤b₀) (A : a₀<a₁) (L : b₀<b₁)
    (W : ∀ q∈isolatedStationArea a₀ a₁ b₀ b₁,actualStationFirstWindow S B x s q) :
    stationDifference
      (fun a b=>∫ q, ∫ y,lowerLipStrength s (y+x+q.1+q.2)
        ∂(guideCDF S.dynamics δ hd (S.dynamics_gap δ hg)).measure ∂exposureMeasure a b)
      a₀ a₁ b₀ b₁ = 0 := by
  let f := stationActualComplianceProfile S x s δ hd hg
  have hI := actual_station_compliance_profile_integrable S x s δ a₁ b₁ hd hg hs (B₀.trans L.le)
  have cuts : (fun a b=>stationActualComplianceCut S x s δ hd hg a b)=
      stationExposureIntegral f := by
    funext a b
    unfold stationActualComplianceCut stationExposureIntegral
    rw [exposure_station_restrict]
  change stationDifference (fun a b=>stationActualComplianceCut S x s δ hd hg a b) a₀ a₁ b₀ b₁=0
  rw [cuts,actual_station_difference_localizes_rectangle f a₀ a₁ b₀ b₁ A₀ B₀ A L hI]
  have ms : MeasurableSet (isolatedStationArea a₀ a₁ b₀ b₁) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  calc
    _ = ∫ _q in isolatedStationArea a₀ a₁ b₀ b₁,(0:ℝ) ∂(volume.prod volume) := by
      apply setIntegral_congr_fun ms
      intro q hq
      obtain ⟨_,_,upper⟩ := W q hq
      exact actual_station_compliance_profile_dark S x s δ hd hg q (upper.trans_le (min_le_left _ _))
    _ = 0 := integral_zero _ _

/-- Including the physical common factor in `pw:cut` leaves the dark
station comparison unchanged. The same M and frequency are used on
all four settled preparations. -/
theorem actual_four_station_compliance_cut_zero
    (S : SpectralPort ι) (B : BaseFirstTwo S) (M x s δ a₀ a₁ b₀ b₁ : ℝ)
    (hd : 0<δ) (hg : ∀ i,δ≤S.mass i^2) (hs : 0<s)
    (A₀ : 0≤a₀) (B₀ : 0≤b₀) (A : a₀<a₁) (L : b₀<b₁)
    (W : ∀ q∈isolatedStationArea a₀ a₁ b₀ b₁,actualStationFirstWindow S B x s q) :
    stationDifference
      (fun a b=>M/(8*Real.pi)*(stationActualComplianceCut S x s δ hd hg a b))
      a₀ a₁ b₀ b₁ = 0 := by
  have H := original_four_station_compliance_cut_zero S B x s δ a₀ a₁ b₀ b₁ hd hg hs A₀ B₀ A L W
  change stationDifference (fun a b=>stationActualComplianceCut S x s δ hd hg a b) a₀ a₁ b₀ b₁=0 at H
  simp only [stationDifference] at H ⊢
  linear_combination (M/(8*Real.pi))*H

#print axioms actual_station_compliance_full_integrable
#print axioms actual_station_compliance_profile_integrable
#print axioms actual_station_compliance_profile_dark
#print axioms original_four_station_compliance_cut_zero
#print axioms actual_four_station_compliance_cut_zero
end
end SAQG.Full.Dynamics.Section31
