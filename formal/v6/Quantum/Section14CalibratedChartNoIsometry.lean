import Quantum.Section14ChartMapTaylor
import Quantum.Section14MetricJetLimits

/-! A no-isometry theorem using the actual calibrated five-dimensional
charts, avoiding any assumption of curvature naturality. The second jet
of a possible change of chart vanishes by first-order metric comparison.
The opposed signed quadratic corrections are incompatible with the
polarization of any symmetric third derivative of that same change. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
open scoped Topology
open Filter Set
namespace SAQG.Quantum

local notation "E" => Section14ChartCoord
local notation "puncturedZero" => 𝓝[≠] (0:ℝ)

private theorem section14ChartMatrix_zero : section14SymmTraceFreeMatrix 0=0 := by
  simpa using section14CoordMatrix_smul 0 (0:E)

private theorem section14ChartCommSquare_zero_left (y : E) : section14ChartCommSquare 0 y=0 := by
  simp [section14ChartCommSquare,section14ChartMatrix_zero,section14Comm,section14FrobSq]

theorem section14PhysicalMetrics_at_calibration (c : ℝ) (hc : c≠0) (h : E) :
    section14SpatialChartMetric 0 h h=section14CoordPair h h ∧
    section14CompactChartMetric c 0 h h=section14CoordPair h h := by
  have hS := section14MetricReading_uniform_twoJet (section14SymmTraceFreeMatrix 0)
    (section14SymmTraceFreeMatrix h) (section14SymmTraceFreeMatrix_properties 0).1
    (section14SymmTraceFreeMatrix_properties h).1
    (by simp [section14ChartMatrix_zero, section14FrobSq])
  have hC := section14CompactReading_uniform_twoJet c hc (section14SymmTraceFreeMatrix 0)
    (section14SymmTraceFreeMatrix h) (section14SymmTraceFreeMatrix_properties 0).1
    (by simp [section14ChartMatrix_zero, section14FrobSq])
  have hZero : section14FrobSq (section14SymmTraceFreeMatrix 0)=0 := by
    simp [section14ChartMatrix_zero,section14FrobSq]
  rw [←section14CoordPair_self h] at hS hC
  change |section14HomogeneousMetricReading _ _-(section14CoordPair h h+
    (1/3)*section14ChartCommSquare 0 h)|≤_ at hS
  change |section14HomogeneousCompactReading c _ _-(section14CoordPair h h+
    (-c^2/12)*section14ChartCommSquare 0 h)|≤_ at hC
  have hS' : section14HomogeneousMetricReading (section14SymmTraceFreeMatrix 0)
      (section14SymmTraceFreeMatrix h)-section14CoordPair h h=0 :=
    abs_nonpos_iff.mp (by simpa [section14ChartCommSquare_zero_left,hZero] using hS)
  have hC' : section14HomogeneousCompactReading c (section14SymmTraceFreeMatrix 0)
      (section14SymmTraceFreeMatrix h)-section14CoordPair h h=0 :=
    abs_nonpos_iff.mp (by simpa [section14ChartCommSquare_zero_left,hZero] using hC)
  exact ⟨(section14SpatialChartMetric_eq_actual_reading 0 h).trans (sub_eq_zero.mp hS'),
    (section14CompactChartMetric_eq_actual_reading c 0 h).trans (sub_eq_zero.mp hC')⟩

private theorem section14ChartPair_quotient (V : ℝ → E) (v w : E) (k : ℝ → ℝ)
    (hV : Tendsto V puncturedZero (𝓝 v))
    (hW : Tendsto (fun t => (k t)⁻¹ • (V t-v)) puncturedZero (𝓝 w)) :
    Tendsto (fun t => (section14CoordPair (V t) (V t)-section14CoordPair v v)/k t)
      puncturedZero (𝓝 (section14CoordPair w v+section14CoordPair v w)) := by
  have hL := (section14CoordPair_continuous.tendsto (w,v)).comp (hW.prodMk_nhds hV)
  have hR := (section14CoordPair_continuous.tendsto (v,w)).comp (tendsto_const_nhds.prodMk_nhds hW)
  apply (hL.add hR).congr'
  filter_upwards with t
  change section14CoordPair ((k t)⁻¹ • (V t-v)) (V t)+
    section14CoordPair v ((k t)⁻¹ • (V t-v))=_
  simp only [section14CoordPair_smul_left, section14CoordPair_smul_right,
    section14CoordPair_sub_left, section14CoordPair_sub_right, div_eq_inv_mul]
  ring

/-- The isometry hypothesis fixes the second-order quotient of the
squared tangent lengths, through the actual opposed metric jets. -/
theorem section14ChartIsometry_kineticQuotient (c : ℝ) (hc : c≠0)
    (s : Set E) (f : E → E) (hOpen : IsOpen s) (hSmooth : ContDiffOn ℝ 3 f s)
    (hMetric : ∀ p ∈ s, ∀ H : E,
      section14SpatialChartMetric p H H=section14CompactChartMetric c (f p)
        (fderiv ℝ f p H) (fderiv ℝ f p H))
    (h0 : 0∈s) (hf0 : f 0=0) (x y : E) :
    Tendsto (fun u => (section14CoordPair (fderiv ℝ f (u • x) y) (fderiv ℝ f (u • x) y)-
      section14CoordPair (fderiv ℝ f 0 y) (fderiv ℝ f 0 y))/u^2) puncturedZero
      (𝓝 ((1/3)*section14ChartCommSquare x y+
        (c^2/12)*section14ChartCommSquare (fderiv ℝ f 0 x) (fderiv ℝ f 0 y))) := by
  let P := fderiv ℝ f 0
  let V (u : ℝ) := fderiv ℝ f (u • x) y
  let A (u : ℝ) := u⁻¹ • f (u • x)
  have hDiff : ContDiffAt ℝ 3 f 0 := (hSmooth 0 h0).contDiffAt (hOpen.mem_nhds h0)
  have hA : Tendsto A puncturedZero (𝓝 (P x)) := section14ChartMap_firstSlope hDiff hf0 x
  have hLine : Continuous (fun u : ℝ => u • x) := continuous_id.smul continuous_const
  have hV : Tendsto V puncturedZero (𝓝 (P y)) := by
    have hD : ContinuousAt (fderiv ℝ f) ((0:ℝ) • x) :=
      (by simpa using (hDiff.fderiv_right (m := 2) (by decide)).continuousAt)
    have hCL : ContinuousAt (fun u : ℝ => fderiv ℝ f (u • x)) 0 :=
      hD.comp (f := fun u : ℝ => u • x) (x := (0:ℝ)) hLine.continuousAt
    have hL := (hCL.clm_apply (g := fun _ : ℝ => y) continuousAt_const).tendsto
    simpa [V,P,Function.comp_def] using hL.mono_left (nhdsWithin_le_nhds : puncturedZero ≤ 𝓝 (0:ℝ))
  have hP : section14CoordPair y y=section14CoordPair (P y) (P y) := by
    have hh := hMetric 0 h0 y
    rw [hf0, (section14PhysicalMetrics_at_calibration c hc y).1,
      (section14PhysicalMetrics_at_calibration c hc (P y)).2] at hh
    exact hh
  have hs := (hLine.tendsto 0).eventually
    (show s ∈ 𝓝 ((0:ℝ) • x) by simpa using hOpen.mem_nhds h0)
  have hs' : ∀ᶠ u : ℝ in puncturedZero, u • x∈s := hs.filter_mono nhdsWithin_le_nhds
  have hn : ∀ᶠ u : ℝ in puncturedZero, u≠0 := by
    filter_upwards [(self_mem_nhdsWithin : ({(0:ℝ)}ᶜ : Set ℝ) ∈ puncturedZero)] with u hu
    exact fun he => hu (by simp [he])
  have hR := section14ScaledSpatialMetric (fun _ => x) (fun _ => y) x y
    tendsto_const_nhds tendsto_const_nhds
  have hC := section14ScaledCompactMetric c hc A V (P x) (P y) hA hV
  have hSub := hR.sub hC
  have he : (1/3)*section14ChartCommSquare x y-(-c^2/12)*section14ChartCommSquare (P x) (P y)=
      (1/3)*section14ChartCommSquare x y+(c^2/12)*section14ChartCommSquare (P x) (P y) := by ring
  rw [he] at hSub
  apply hSub.congr'
  filter_upwards [hs',hn] with u hu hn
  have hp : u • A u=f (u • x) := by simp [A,smul_smul,hn]
  change (section14SpatialChartMetric (u • x) y y-section14CoordPair y y)/u^2-
      (section14CompactChartMetric c (u • A u) (V u) (V u)-section14CoordPair (V u) (V u))/u^2=
    (section14CoordPair (V u) (V u)-section14CoordPair (P y) (P y))/u^2
  have hh := hMetric (u • x) hu y
  change section14SpatialChartMetric (u • x) y y=section14CompactChartMetric c (f (u • x)) (V u) (V u) at hh
  rw [hp,hh,hP]
  ring

/-- No C³ isometry of the exact coordinate metrics can identify the
calibrated centers of these charts. The result does not assume a
curvature transfer theorem, any derivative-jet equation, or a
particular orbit orientation for the unidentified isometry. -/
theorem section14NoCalibratedKineticChartIdentification (c : ℝ) (hc : c≠0)
    (s : Set E) (f : E → E) (hOpen : IsOpen s) (hSmooth : ContDiffOn ℝ 3 f s)
    (hMetric : ∀ p ∈ s, ∀ H : E,
      section14SpatialChartMetric p H H=section14CompactChartMetric c (f p)
        (fderiv ℝ f p H) (fderiv ℝ f p H))
    (h0 : 0∈s) (hf0 : f 0=0) : False := by
  let P := fderiv ℝ f 0
  have hF : ContDiffAt ℝ 3 f 0 := (hSmooth 0 h0).contDiffAt (hOpen.mem_nhds h0)
  have hP (y : E) : section14CoordPair y y=section14CoordPair (P y) (P y) := by
    have hh := hMetric 0 h0 y
    rw [hf0, (section14PhysicalMetrics_at_calibration c hc y).1,
      (section14PhysicalMetrics_at_calibration c hc (P y)).2] at hh
    exact hh
  have hPInj : Function.Injective P := by
    intro x y he
    apply sub_eq_zero.mp
    apply section14CoordPair_self_zero
    rw [hP,map_sub,he,sub_self]
    simp [section14CoordPair,section14ChartMatrix_zero,tripletPair]
  have hPSurj : Function.Surjective P :=
    (LinearMap.injective_iff_surjective (f := P.toLinearMap)).mp hPInj
  have hV (x y : E) : Tendsto (fun u : ℝ => fderiv ℝ f (u • x) y)
      puncturedZero (𝓝 (P y)) := by
    have hLine : Continuous (fun u : ℝ => u • x) := continuous_id.smul continuous_const
    have hD : ContinuousAt (fderiv ℝ f) ((0:ℝ) • x) := by
      simpa using (hF.fderiv_right (m := 2) (by decide)).continuousAt
    have hCL : ContinuousAt (fun u : ℝ => fderiv ℝ f (u • x)) 0 :=
      hD.comp (f := fun u : ℝ => u • x) (x := (0:ℝ)) hLine.continuousAt
    have hL := (hCL.clm_apply (g := fun _ : ℝ => y) continuousAt_const).tendsto
    simpa [P,Function.comp_def] using hL.mono_left (nhdsWithin_le_nhds : puncturedZero ≤ 𝓝 (0:ℝ))
  have hK := section14ChartIsometry_kineticQuotient c hc s f hOpen hSmooth hMetric h0 hf0
  have hu : Tendsto (fun u : ℝ => u) puncturedZero (𝓝 0) := nhdsWithin_le_nhds
  have hn : ∀ᶠ u : ℝ in puncturedZero, u≠0 := by
    filter_upwards [(self_mem_nhdsWithin : ({(0:ℝ)}ᶜ : Set ℝ) ∈ puncturedZero)] with u hu
    exact fun he => hu (by simp [he])
  have hFirst (x y : E) : section14CoordPair (P y) (section14D₂ f 0 x y)=0 := by
    let V (u : ℝ) := fderiv ℝ f (u • x) y
    let d (u : ℝ) := section14CoordPair (V u) (V u)-section14CoordPair (P y) (P y)
    have hW := section14ChartMap_rate_firstSlope hF x y
    have hAnalytic := section14ChartPair_quotient V (P y) (section14D₂ f 0 x y) id (hV x y) hW
    have hZero : Tendsto (fun u : ℝ => d u/u) puncturedZero (𝓝 0) := by
      have hh := (hK x y).mul hu
      rw [mul_zero] at hh
      apply hh.congr'
      filter_upwards [hn] with u hne
      change d u/u^2*u=d u/u
      field_simp [hne]
    have hEq := tendsto_nhds_unique hAnalytic hZero
    rw [section14CoordPair_swap (section14D₂ f 0 x y)] at hEq
    linarith only [hEq]
  have hSecond := section14ChartFirstJet_forces_secondDerivative_zero P (section14D₂ f 0)
    hPSurj (section14ChartMap_Hessian_symm hF) hFirst
  refine section14NoCalibratedChartSecondJet c P (section14D₃ f 0)
    (section14ChartMap_third_symm₁ hF) (section14ChartMap_third_symm₂ hOpen h0 hSmooth) ?_
  intro x y
  let V (u : ℝ) := fderiv ℝ f (u • x) y
  let T := section14D₃ f 0 x x y
  have hW := section14ChartMap_rate_secondSlope hOpen h0 hSmooth x y (hSecond x y)
  have hAnalytic := section14ChartPair_quotient V (P y) ((1/2:ℝ) • T) (fun u => u^2) (hV x y) hW
  have hEq := tendsto_nhds_unique hAnalytic (hK x y)
  rw [section14CoordPair_smul_left,section14CoordPair_smul_right,section14CoordPair_swap T] at hEq
  change section14CoordPair (P y) T=_
  linarith only [hEq]

theorem section14NoCalibratedChartLocalIsometry (c : ℝ) (hc : c≠0)
    (s t : Set E) (f g : E → E) (h : Section14LocalChartIsometry c s t f g)
    (h0 : 0∈s) (hf0 : f 0=0) : False :=
  section14NoCalibratedKineticChartIdentification c hc s f h.sourceOpen h.smooth
    (fun p hp H => h.preservesPhysicalMetric p hp H H) h0 hf0

#print axioms section14PhysicalMetrics_at_calibration
#print axioms section14NoCalibratedKineticChartIdentification
#print axioms section14ChartIsometry_kineticQuotient
#print axioms section14NoCalibratedChartLocalIsometry
end SAQG.Quantum
