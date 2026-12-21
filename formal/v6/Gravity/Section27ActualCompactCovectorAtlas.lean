import Gravity.Section27ActualLinearCovectorTrace

/-! The compact refinement selects nested rectangular restrictions of
the actual native chart readouts. The test patch, the larger measured
Poincare box and the still larger region where the same chart gets
positive trace weight are distinguished. Compactness is that of the
actual four-core quotient, not an assumed atlas property. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Topology MeasureTheory
namespace SAQG.Full.Gravity.ProductScreen

local instance compactCovectorMeasure : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance compactCovectorBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

structure ActualNativeOpenData where
  chart : ActualScalarChart
  region : Set FourCoreScreen
  regionOpen : IsOpen region
  coord : FourCoreScreen→(ℝ×ℝ)
  coordContinuous : ContinuousOn coord region
  coordDomain : MapsTo coord region (actualScalarChartDomain chart)
  coordInverse : ∀ p∈region,actualScalarChartToScreen chart (coord p)=p

def nativeOpenBox (z : ℝ×ℝ) (r : ℝ) : Set (ℝ×ℝ) :=
  Ioo (z.1-r) (z.1+r) ×ˢ Ioo (z.2-r) (z.2+r)

def nativeEnergyBox (z : ℝ×ℝ) (r : ℝ) : Set (ℝ×ℝ) :=
  Ioc (z.1-r) (z.1+r) ×ˢ Ioc (z.2-r) (z.2+r)

def nativeClosedBox (z : ℝ×ℝ) (r : ℝ) : Set (ℝ×ℝ) :=
  Icc (z.1-r) (z.1+r) ×ˢ Icc (z.2-r) (z.2+r)

def actualNativeBoxRegion (C : ActualNativeOpenData) (B : Set (ℝ×ℝ)) : Set FourCoreScreen :=
  C.region ∩ C.coord ⁻¹' B

theorem actual_native_box_region_open (C : ActualNativeOpenData)
    {B : Set (ℝ×ℝ)} (hB : IsOpen B) : IsOpen (actualNativeBoxRegion C B) :=
  C.coordContinuous.isOpen_inter_preimage C.regionOpen hB

private theorem nativeEnergyBetween {z : ℝ×ℝ} {r : ℝ} (hr : 0<r) :
    nativeOpenBox z r⊆nativeEnergyBox z (2*r) ∧
      nativeEnergyBox z (2*r)⊆nativeOpenBox z (3*r) ∧
      nativeOpenBox z (3*r)⊆nativeClosedBox z (3*r) := by
  refine ⟨?_,?_,prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self⟩
  all_goals
    rintro w ⟨hw,hw'⟩
    exact ⟨⟨by linarith only [hw.1,hr],by linarith only [hw.2,hr]⟩,
      ⟨by linarith only [hw'.1,hr],by linarith only [hw'.2,hr]⟩⟩

structure ActualNativeBoxAt (p : FourCoreScreen) where
  native : ActualNativeOpenData
  memNative : p∈native.region
  radius : ℝ
  radiusPos : 0<radius
  ambientClosedBox : nativeClosedBox (native.coord p) (3*radius) ⊆ actualScalarChartDomain native.chart

def ActualNativeBoxAt.testRegion {p : FourCoreScreen} (W : ActualNativeBoxAt p) : Set FourCoreScreen :=
  actualNativeBoxRegion W.native (nativeOpenBox (W.native.coord p) W.radius)

def ActualNativeBoxAt.energyRegion {p : FourCoreScreen} (W : ActualNativeBoxAt p) : Set FourCoreScreen :=
  actualNativeBoxRegion W.native (nativeEnergyBox (W.native.coord p) (2*W.radius))

def ActualNativeBoxAt.tracePatch {p : FourCoreScreen} (W : ActualNativeBoxAt p) :
    ActualCovectorPatch where
  chart := W.native.chart
  region := actualNativeBoxRegion W.native (nativeOpenBox (W.native.coord p) (3*W.radius))
  openRegion := actual_native_box_region_open W.native (isOpen_Ioo.prod isOpen_Ioo)
  coord := W.native.coord
  coordContinuous := W.native.coordContinuous.mono inter_subset_left
  compactCoordinates := nativeClosedBox (W.native.coord p) (3*W.radius)
  coordinatesCompact := isCompact_Icc.prod isCompact_Icc
  compactInDomain := W.ambientClosedBox
  coordRange := fun _ hx=>(nativeEnergyBetween W.radiusPos).2.2 hx.2
  coordInverse := fun x hx=>W.native.coordInverse x hx.1

theorem actual_native_box_test_contains {p : FourCoreScreen} (W : ActualNativeBoxAt p) :
    IsOpen W.testRegion ∧ p∈W.testRegion := by
  refine ⟨actual_native_box_region_open W.native (isOpen_Ioo.prod isOpen_Ioo),W.memNative,?_⟩
  exact ⟨⟨sub_lt_self _ W.radiusPos,lt_add_of_pos_right _ W.radiusPos⟩,
    ⟨sub_lt_self _ W.radiusPos,lt_add_of_pos_right _ W.radiusPos⟩⟩

theorem actual_native_box_nested {p : FourCoreScreen} (W : ActualNativeBoxAt p) :
    W.testRegion⊆W.energyRegion ∧ W.energyRegion⊆W.tracePatch.region :=
  ⟨fun _ hx=>⟨hx.1,(nativeEnergyBetween W.radiusPos).1 hx.2⟩,
    fun _ hx=>⟨hx.1,(nativeEnergyBetween W.radiusPos).2.1 hx.2⟩⟩

theorem actual_native_box_energy_measurable {p : FourCoreScreen} (W : ActualNativeBoxAt p) :
    MeasurableSet W.energyRegion := by
  have h := (continuousOn_iff_continuous_domRestrict.mp W.native.coordContinuous).measurable
  change MeasurableSet (W.native.region ∩ W.native.coord ⁻¹' nativeEnergyBox (W.native.coord p) (2*W.radius))
  have hB : MeasurableSet (nativeEnergyBox (W.native.coord p) (2*W.radius)) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  have hS := (MeasurableEmbedding.subtypeVal W.native.regionOpen.measurableSet).measurableSet_image.mpr
    (h hB)
  convert hS using 1
  ext x
  exact ⟨fun hx=>⟨⟨x,hx.1⟩,hx.2,rfl⟩,by rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩⟩

/-- Construct a suitable compact coordinate restriction from the true
open native chart at the point. No global Euclidean covering is assumed. -/
theorem actual_native_open_data_has_nested_box
    (C : ActualNativeOpenData) {p : FourCoreScreen} (hp : p∈C.region) :
    Nonempty (ActualNativeBoxAt p) := by
  let z := C.coord p
  have zD : z∈actualScalarChartDomain C.chart := C.coordDomain hp
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp (actual_scalar_chart_domain_open C.chart) z zD
  let r := ε/4
  have hr : 0<r := by dsimp [r]; positivity
  refine ⟨⟨C,hp,r,hr,?_⟩⟩
  rintro w ⟨h₁,h₂⟩
  apply hBall
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  have h₁' : abs (w.1-z.1)≤3*r := abs_le.mpr
    ⟨by linarith only [h₁.1],by linarith only [h₁.2]⟩
  have h₂' : abs (w.2-z.2)≤3*r := abs_le.mpr
    ⟨by linarith only [h₂.1],by linarith only [h₂.2]⟩
  have hR : 3*r<ε := by dsimp [r]; linarith only [hε]
  exact ⟨h₁'.trans_lt hR,h₂'.trans_lt hR⟩

/-- The finite family is chosen using the smaller test regions. Its
strictly larger trace patches therefore cover the actual screen too,
while retaining a larger Poincare integration box at each selection. -/
theorem actual_compact_nested_covector_atlas
    (hLocal : ∀ p,Nonempty (ActualNativeBoxAt p)) :
    ∃ J : Finset FourCoreScreen,J.Nonempty ∧
      ∃ W : ∀ p : J,ActualNativeBoxAt p.val,
        (∀ p,∃ i : J,p∈(W i).testRegion) ∧
        ∀ p,∃ i : J,p∈(W i).tracePatch.region := by
  classical
  let _ := CoverPoincare.actual_four_core_screen_compact
  let _ := CoverPoincare.actual_four_core_screen_connected
  let B := fun p=>Classical.choice (hLocal p)
  obtain ⟨J,hJn,hJ⟩ := CoverPoincare.actual_compact_finite_point_neighborhood_refinement
    (fun p=>(B p).testRegion) (fun p=>(actual_native_box_test_contains (B p)).1)
    (fun p=>(actual_native_box_test_contains (B p)).2)
  refine ⟨J,hJn,fun p=>B p.val,hJ,?_⟩
  intro p
  obtain ⟨i,hi⟩ := hJ p
  have h := actual_native_box_nested (B i.val)
  exact ⟨i,h.2 (h.1 hi)⟩

#print axioms actual_native_box_region_open
#print axioms actual_native_box_test_contains
#print axioms actual_native_box_nested
#print axioms actual_native_box_energy_measurable
#print axioms actual_native_open_data_has_nested_box
#print axioms actual_compact_nested_covector_atlas
end SAQG.Full.Gravity.ProductScreen
end
