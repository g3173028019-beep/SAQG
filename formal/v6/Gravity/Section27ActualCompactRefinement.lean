import Gravity.Section27ActualOpenCoverGraph

/-! Actual compact §27 screen and finite extraction of coordinate-local
analytic witnesses. The selected cover and Poincaré constant are fixed
for the entire test family, not chosen after looking at one test.
Seam neighborhoods are *not* asserted to satisfy the witness package. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set MeasureTheory Filter Topology
namespace SAQG.Full.Gravity.ProductScreen.CoverPoincare

/-- The actual quotient of the two compact parameter rectangles. -/
theorem actual_four_core_screen_compact : CompactSpace FourCoreScreen := by
  let _ : CompactSpace (Icc (-(8:ℝ)) 8) := isCompact_iff_compactSpace.mp isCompact_Icc
  change CompactSpace (Quotient (rectangleSeam 8 8))
  infer_instance

/-- Finite extraction preserves the original labels themselves. -/
theorem actual_compact_finite_point_neighborhood_refinement {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (V : X→Set X) (hOpen : ∀ x,IsOpen (V x)) (mem : ∀ x,x∈V x) :
    ∃ J : Finset X,J.Nonempty ∧ ∀ x,∃ i : J,x∈V i := by
  have whole : (univ : Set X)⊆⋃ x,V x := by
    intro x _
    exact mem_iUnion.2 ⟨x,mem x⟩
  obtain ⟨J,H⟩ := isCompact_univ.elim_finite_subcover V hOpen whole
  have cov (x : X) : ∃ i : J,x∈V i := by
    obtain ⟨y,hy⟩ := mem_iUnion.1 (H (mem_univ x))
    obtain ⟨hyJ,h⟩ := mem_iUnion.1 hy
    exact ⟨⟨y,hyJ⟩,h⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨i,_⟩ := cov x
  exact ⟨J,⟨i,i.2⟩,cov⟩

local instance : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance : BorelSpace FourCoreScreen := ⟨rfl⟩

/-- A genuinely measured analytic witness around a particular original
screen point. A larger region can be used for energy, for instance a
half-open rectangular integration chart around a smaller open patch.
No change of reference mean or density occurs during selection. -/
structure ActualCoordinatePatch {T : Type*}
    (value energy : T→FourCoreScreen→ℝ)
    (coordinateDomain : FourCoreScreen→Set FourCoreScreen)
    (ChartData : (x : FourCoreScreen)→Set FourCoreScreen→Type*) (x : FourCoreScreen) where
  patch : Set FourCoreScreen
  energyRegion : Set FourCoreScreen
  openPatch : IsOpen patch
  centreMem : x∈patch
  regionMeasurable : MeasurableSet energyRegion
  patchInsideEnergyRegion : patch⊆energyRegion
  energyRegionInDomain : energyRegion⊆coordinateDomain x
  chartData : ChartData x patch
  centre : T→ℝ
  boundConstant : ℝ
  boundConstant_nonneg : 0≤boundConstant
  localBound : ∀ test,varianceAbout actualFourCoreQuietArea patch (value test) (centre test)≤
    boundConstant*(∫ z in energyRegion,energy test z ∂actualFourCoreQuietArea)

/-- Select a finite cover of actual certified local coordinate patches,
with all their local data and strict containment requirements retained. -/
theorem actual_four_core_finite_coordinate_refinement {T : Type*}
    (value energy : T→FourCoreScreen→ℝ)
    (coordinateDomain : FourCoreScreen→Set FourCoreScreen)
    (ChartData : (x : FourCoreScreen)→Set FourCoreScreen→Type*)
    (localWitness : ∀ x,Nonempty (ActualCoordinatePatch value energy coordinateDomain ChartData x)) :
    ∃ J : Finset FourCoreScreen,J.Nonempty ∧
      ∃ selected : ∀ i : J,ActualCoordinatePatch value energy coordinateDomain ChartData i,
        ∀ x,∃ i : J,x∈(selected i).patch := by
  classical
  let _ := actual_four_core_screen_compact
  let _ := actual_four_core_screen_connected
  let w := fun x=>Classical.choice (localWitness x)
  obtain ⟨J,H,cov⟩ := actual_compact_finite_point_neighborhood_refinement
    (fun x=>(w x).patch) (fun x=>(w x).openPatch) (fun x=>(w x).centreMem)
  exact ⟨J,H,fun i=>w i.1,cov⟩

/-- Uniform global Dirichlet control from point-local estimates on
the actual screen. The finite cover, positive overlap mass, and
global constant do not depend on the function being tested. -/
theorem actual_four_core_local_coordinates_global_dirichlet {T : Type*}
    (value energy : T→FourCoreScreen→ℝ)
    (coordinateDomain : FourCoreScreen→Set FourCoreScreen)
    (ChartData : (x : FourCoreScreen)→Set FourCoreScreen→Type*)
    (localWitness : ∀ x,Nonempty (ActualCoordinatePatch value energy coordinateDomain ChartData x)) :
    ∃ J : Finset FourCoreScreen, J.Nonempty ∧
      ∃ selected : ∀ i : J,ActualCoordinatePatch value energy coordinateDomain ChartData i,
        (∀ x,∃ i : J,x∈(selected i).patch) ∧
        ∃ K>0,∀ test,
          Integrable (value test) actualFourCoreQuietArea →
          Integrable (fun x=>(value test x)^2) actualFourCoreQuietArea →
          Integrable (energy test) actualFourCoreQuietArea →
          (∀ᵐ x ∂actualFourCoreQuietArea,0≤energy test x) →
          varianceAbout actualFourCoreQuietArea univ (value test)
            (globalPhysicalMean actualFourCoreQuietArea (value test))≤
              K*(∫ x,energy test x ∂actualFourCoreQuietArea) := by
  classical
  obtain ⟨J,Jn,selected,cover⟩ := actual_four_core_finite_coordinate_refinement
    value energy coordinateDomain ChartData localWitness
  let V := fun i : J=>(selected i).patch
  let C := fun i : J=>(selected i).boundConstant
  have Cn (i : J) : 0≤C i := (selected i).boundConstant_nonneg
  have hOpen (i : J) : IsOpen (V i) := (selected i).openPatch
  have hn (i : J) : (V i).Nonempty := ⟨i,(selected i).centreMem⟩
  obtain ⟨anchor,hanchor⟩ := Jn
  obtain ⟨δ,hd,paths⟩ := actual_four_core_finite_open_cover_overlap_paths
    V hOpen hn cover ⟨anchor,hanchor⟩
  let μ := actualFourCoreQuietArea
  have μPos : 0<μ.real univ := by
    have h := actual_four_core_quiet_area_open_positive isOpen_univ
      (show (univ : Set FourCoreScreen).Nonempty from ⟨anchor,mem_univ _⟩)
    exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
  let factor := 2+8*(Fintype.card (↥J):ℝ)^2*(∑ i : J,μ.real (V i))/δ
  have F0 : 0≤factor := by unfold factor; positivity
  let K := 1+factor*(∑ i : J,C i)
  have Ks : 0≤∑ i : J,C i := Finset.sum_nonneg (fun i _=>Cn i)
  have KP : 0<K := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg F0 Ks)
  refine ⟨J,⟨anchor,hanchor⟩,selected,cover,K,KP,?_⟩
  intro test hf hf₂ he ne
  let L := fun i : J=>∫ z in (selected i).energyRegion,energy test z ∂μ
  let E := ∫ z,energy test z ∂μ
  have E0 : 0≤E := integral_nonneg_of_ae ne
  have B := actual_finite_connected_cover_poincare μ μPos (value test) hf hf₂ V
    (fun i=>(hOpen i).measurableSet) (ae_of_all _ cover)
    (fun i=>(selected i).centre test) ⟨anchor,hanchor⟩ (Fintype.card (↥J)) δ hd paths
    L C (fun i=>(selected i).localBound test)
  have sumBound : (∑ i : J,C i*L i)≤(∑ i : J,C i)*E := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left
      (setIntegral_le_integral he ne) (Cn i))
  change varianceAbout μ univ (value test) (globalPhysicalMean μ (value test))≤K*E
  calc
    _ ≤ factor*(∑ i : J,C i*L i) := B
    _ ≤ factor*((∑ i : J,C i)*E) := mul_le_mul_of_nonneg_left sumBound F0
    _ ≤ K*E := by unfold K; nlinarith only [E0]

#print axioms actual_four_core_screen_compact
#print axioms actual_compact_finite_point_neighborhood_refinement
#print axioms actual_four_core_finite_coordinate_refinement
#print axioms actual_four_core_local_coordinates_global_dirichlet
end SAQG.Full.Gravity.ProductScreen.CoverPoincare
