import Gravity.Section27ActualScalarCore

/-! Native derivatives of the faithful actual scalar HeightL2 core. The
same linear representative supplies every derivative; compact local
restrictions give measurable, bounded covectors without imposing
extra regularity on an L² representative selected pointwise.
This is not a new global gradient space or an overlap metric proof. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
namespace SAQG.Full.Gravity.ProductScreen

local instance nativeCovectorsMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance nativeCovectorsBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

private def chooseScalarRepresentative (u : actualSmoothHeightL2Core) : ActualContinuousHeight :=
  Classical.choose (actual_smooth_height_l2_core_unique_representative u.val u.property).exists

private theorem chooseScalarRepresentative_spec (u : actualSmoothHeightL2Core) :
    ActualNativeSmooth (chooseScalarRepresentative u) ∧
      actualHeightEmbedding (chooseScalarRepresentative u)=u.val :=
  Classical.choose_spec (actual_smooth_height_l2_core_unique_representative u.val u.property).exists

/-- Canonical linear choice of the unique actual continuous height, not
a choice of arbitrary measured representatives on individual patches. -/
def actualSmoothRepresentative : actualSmoothHeightL2Core →ₗ[ℝ] ActualContinuousHeight where
  toFun := chooseScalarRepresentative
  map_add' := by
    intro u v
    apply actual_height_embedding_injective
    simp only [map_add,(chooseScalarRepresentative_spec _).2]
    rfl
  map_smul' := by
    intro r u
    apply actual_height_embedding_injective
    simp only [map_smul,(chooseScalarRepresentative_spec _).2,RingHom.id_apply]
    rfl

theorem actual_smooth_representative_native (u : actualSmoothHeightL2Core) :
    ActualNativeSmooth (actualSmoothRepresentative u) :=
  (chooseScalarRepresentative_spec u).1

theorem actual_smooth_representative_embeds (u : actualSmoothHeightL2Core) :
    actualHeightEmbedding (actualSmoothRepresentative u)=u.val :=
  (chooseScalarRepresentative_spec u).2

def actualNativeCovector (j : ActualScalarChart) (u : actualSmoothHeightL2Core)
    (q : ℝ×ℝ) : (ℝ×ℝ)→L[ℝ]ℝ :=
  fderiv ℝ (actualScalarPullback j (actualSmoothRepresentative u)) q

theorem actual_native_covector_continuousOn (j : ActualScalarChart)
    (u : actualSmoothHeightL2Core) :
    ContinuousOn (actualNativeCovector j u) (actualScalarChartDomain j) :=
  ((actual_smooth_representative_native u) j).continuousOn_fderiv_of_isOpen
    (actual_scalar_chart_domain_open j) (by simp)

private theorem nativeCovector_differentiable (j : ActualScalarChart)
    (u : actualSmoothHeightL2Core) {q : ℝ×ℝ} (h : q∈actualScalarChartDomain j) :
    DifferentiableAt ℝ (actualScalarPullback j (actualSmoothRepresentative u)) q := by
  have H := ((actual_smooth_representative_native u) j).differentiableOn (by simp)
  exact (H q h).differentiableAt ((actual_scalar_chart_domain_open j).mem_nhds h)

theorem actual_native_covector_add (j : ActualScalarChart)
    (u v : actualSmoothHeightL2Core) {q : ℝ×ℝ} (h : q∈actualScalarChartDomain j) :
    actualNativeCovector j (u+v) q=actualNativeCovector j u q+actualNativeCovector j v q := by
  unfold actualNativeCovector
  rw [map_add]
  change fderiv ℝ (actualScalarPullback j (actualSmoothRepresentative u)+
    actualScalarPullback j (actualSmoothRepresentative v)) q=_
  exact fderiv_add (nativeCovector_differentiable j u h) (nativeCovector_differentiable j v h)

theorem actual_native_covector_smul (j : ActualScalarChart) (r : ℝ)
    (u : actualSmoothHeightL2Core) {q : ℝ×ℝ} (h : q∈actualScalarChartDomain j) :
    actualNativeCovector j (r • u) q=r • actualNativeCovector j u q := by
  unfold actualNativeCovector
  rw [map_smul]
  change fderiv ℝ (r • actualScalarPullback j (actualSmoothRepresentative u)) q=_
  exact fderiv_const_smul (nativeCovector_differentiable j u h) r

/-- A compactly localized piece of a designated actual native chart.
The equality of native inverse readouts prevents a patch from silently
using another sheet or a different intervening weld. -/
structure ActualCovectorPatch where
  chart : ActualScalarChart
  region : Set FourCoreScreen
  openRegion : IsOpen region
  coord : FourCoreScreen→(ℝ×ℝ)
  coordContinuous : ContinuousOn coord region
  compactCoordinates : Set (ℝ×ℝ)
  coordinatesCompact : IsCompact compactCoordinates
  compactInDomain : compactCoordinates⊆actualScalarChartDomain chart
  coordRange : MapsTo coord region compactCoordinates
  coordInverse : ∀ x∈region,actualScalarChartToScreen chart (coord x)=x

def actualRestrictedCovector (A : ActualCovectorPatch)
    (u : actualSmoothHeightL2Core) (v : ℝ×ℝ) : FourCoreScreen→ℝ :=
  A.region.indicator (fun p=>actualNativeCovector A.chart u (A.coord p) v)

theorem actual_restricted_covector_measurable (A : ActualCovectorPatch)
    (u : actualSmoothHeightL2Core) (v : ℝ×ℝ) :
    Measurable (actualRestrictedCovector A u v) := by
  classical
  have hc : ContinuousOn (fun q=>actualNativeCovector A.chart u q v)
      (actualScalarChartDomain A.chart) :=
    (actual_native_covector_continuousOn A.chart u).clm_apply continuousOn_const
  have h := hc.comp A.coordContinuous (fun p hp=>A.compactInDomain (A.coordRange hp))
  change Measurable (A.region.indicator (fun p=>actualNativeCovector A.chart u (A.coord p) v))
  change Measurable (A.region.piecewise (fun p=>actualNativeCovector A.chart u (A.coord p) v) (fun _=>0))
  exact h.measurable_piecewise continuousOn_const A.openRegion.measurableSet

theorem actual_restricted_covector_bounded (A : ActualCovectorPatch)
    (u : actualSmoothHeightL2Core) (v : ℝ×ℝ) :
    ∃ C≥0,∀ x,|actualRestrictedCovector A u v x|≤C := by
  have hc : ContinuousOn (fun q=>|actualNativeCovector A.chart u q v|)
      A.compactCoordinates :=
    ContinuousOn.mono (((actual_native_covector_continuousOn A.chart u).clm_apply continuousOn_const).abs)
      A.compactInDomain
  obtain ⟨C,hC⟩ := A.coordinatesCompact.bddAbove_image hc
  refine ⟨max C 0,le_max_right _ _,fun x=>?_⟩
  by_cases hx : x∈A.region
  · rw [actualRestrictedCovector,indicator_of_mem hx]
    exact (hC ⟨A.coord x,A.coordRange hx,rfl⟩).trans (le_max_left _ _)
  · rw [actualRestrictedCovector,indicator_of_notMem hx,abs_zero]
    exact le_max_right _ _

theorem actual_restricted_covector_add (A : ActualCovectorPatch)
    (u w : actualSmoothHeightL2Core) (v : ℝ×ℝ) :
    actualRestrictedCovector A (u+w) v=
      actualRestrictedCovector A u v+actualRestrictedCovector A w v := by
  funext x
  unfold actualRestrictedCovector
  by_cases hx : x∈A.region
  · simp only [Pi.add_apply,indicator_of_mem hx,
      actual_native_covector_add A.chart u w (A.compactInDomain (A.coordRange hx))]
    rfl
  · simp [hx,Pi.add_apply]

theorem actual_restricted_covector_smul (A : ActualCovectorPatch)
    (r : ℝ) (u : actualSmoothHeightL2Core) (v : ℝ×ℝ) :
    actualRestrictedCovector A (r • u) v=r • actualRestrictedCovector A u v := by
  funext x
  unfold actualRestrictedCovector
  by_cases hx : x∈A.region
  · simp only [Pi.smul_apply,indicator_of_mem hx,
      actual_native_covector_smul A.chart r u (A.compactInDomain (A.coordRange hx))]
    rfl
  · simp [hx,Pi.smul_apply]

#print axioms actual_smooth_representative_native
#print axioms actual_smooth_representative_embeds
#print axioms actual_native_covector_continuousOn
#print axioms actual_native_covector_add
#print axioms actual_native_covector_smul
#print axioms actual_restricted_covector_measurable
#print axioms actual_restricted_covector_bounded
#print axioms actual_restricted_covector_add
#print axioms actual_restricted_covector_smul
end SAQG.Full.Gravity.ProductScreen
end
