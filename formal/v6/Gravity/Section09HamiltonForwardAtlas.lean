import Gravity.Section09HamiltonForwardTable
import Section09ActualRegisteredRingMasks

/-! §9. The finite row table evaluated on the actual registered moving
history in the normalized mask atlas. Deck selection is taken once
for the base and the moved site, on the same physical chart collar. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Metric
open scoped ContDiff
namespace SAQG.Sections.Gravity.Smooth9.RingMask
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialExterior
open SAQG.Sections.Gravity.MaterialMarkRemainder

def hNormalizedSite (x : Coord) : MovingInput := (spacetimeChart.symm x,0)

def hActualHistory (f : LiftedTube→FieldOffsets) (q : MovingInput) : MovingInput :=
  actualHistoryInput f (readLiftedPhysicalSite q.1)

def hActualAxialMap (Ψ : Coord→Coord) : MovingInput→MovingInput :=
  actualAxialSpacetimeExtension (inChart spacetimeChart Ψ)

def hNormalizedTable (f : LiftedTube→FieldOffsets) (Ψ : Coord→Coord) (χ : MovingInput→ℝ)
    (b : MovingInput→MaterialSmallMatrix) (c : MovingInput→ℝ) (x : Coord) :
    HamiltonForwardSlot→ℝ :=
  actualHamiltonFirstJet (hActualHistory f) (hActualAxialMap Ψ) χ b c (hNormalizedSite x)

@[simp] theorem original_Hamilton_normalized_moved_site (Ψ : Coord→Coord) (x : Coord) :
    hActualAxialMap Ψ (hNormalizedSite x) = hNormalizedSite (Ψ x) := by
  simp [hActualAxialMap,hNormalizedSite,inChart,actualAxialSpacetimeExtension]

@[simp] theorem original_Hamilton_normalized_history_native (f : LiftedTube→FieldOffsets)
    (x : Coord) : hActualHistory f (hNormalizedSite x)=normalizedActualHistoryPoint f x := rfl

theorem original_Hamilton_actual_normalized_moved_history (f : LiftedTube→FieldOffsets)
    (Ψ : Coord→Coord) (x : Coord) :
    hActualHistory f (hActualAxialMap Ψ (hNormalizedSite x))=normalizedActualHistoryPoint f (Ψ x) := by
  rw [original_Hamilton_normalized_moved_site,original_Hamilton_normalized_history_native]

theorem original_Hamilton_moved_normalized_same_mask_collar {ι : Type*} (O : ι→Set Spacetime)
    (U : ∀ i,IsOpen (O i))
    (A : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing) :
    ∃ r>0,∀ (Ψ : Coord→Coord),
      (∀ k x, Ψ (x+latticeVector k)=Ψ x+latticeVector k) →
      ∀ C∈A.charts,∀ x∈tsupport (atlasWeight (physicalChartDomains O) A C),
        dist (Ψ x) x<r →
        ∃ k : Lattice, x-latticeVector k∈closedBall C.center C.bump.rOut ∧
          (hNormalizedSite (x-latticeVector k)).1∈O C.nativeIndex ∧
          (hActualAxialMap Ψ (hNormalizedSite (x-latticeVector k))).1∈O C.nativeIndex ∧
          hActualAxialMap Ψ (hNormalizedSite (x-latticeVector k)) =
            hNormalizedSite (Ψ x-latticeVector k) := by
  obtain ⟨r,r₀,R⟩ := native_masks_common_moved_site_width (physicalChartDomains O) A
    (fun i=>(U i).preimage spacetimeChart.symm.continuous)
  refine ⟨r,r₀,?_⟩
  intro Ψ E C HC x HX hdist
  obtain ⟨k,Rk,Rx,Ry⟩ := R C HC x HX (Ψ x) hdist
  have Y : Ψ (x-latticeVector k)=Ψ x-latticeVector k := by
    have V := E k (x-latticeVector k)
    rw [sub_add_cancel] at V
    exact eq_sub_of_add_eq V.symm
  refine ⟨k,Rk,Rx,?_,?_⟩
  · rw [original_Hamilton_normalized_moved_site,Y]
    exact Ry
  · rw [original_Hamilton_normalized_moved_site,Y]

/-- Every native-coordinate output row is the genuine physical operation
on the one lifted history, not the fixed-point jet of an independently
chosen chart. The full-array case exposes all sixteen entries and the
mark; symmetry reduction is a separate measured-route operation. -/
theorem original_Hamilton_normalized_table_physical_row
    (p : ChartParameters) (f : LiftedTube→FieldOffsets) (Ψ : Coord→Coord) (χ : MovingInput→ℝ)
    (b : MovingInput→MaterialSmallMatrix) (c : MovingInput→ℝ)
    (x : Coord) (row : Option HamiltonMetricRows)
    (hX : DifferentiableAt ℝ (hActualHistory f) (hNormalizedSite (Ψ x)))
    (hL : ∀ a,DifferentiableAt ℝ (fun y=>movingLaboratory p y a)
      (normalizedActualHistoryPoint f (Ψ x)))
    (hU : DifferentiableAt ℝ (movingU p) (normalizedActualHistoryPoint f (Ψ x))) :
    nativeHamiltonForwardRow p row (hNormalizedTable f Ψ χ b c x) =
      match row with
      | none => χ (hNormalizedSite x)*actualHamiltonMark p (hActualHistory f) (hNormalizedSite x)+
          (1-χ (hNormalizedSite x))*c (hNormalizedSite x)
      | some (i,j) => χ (hNormalizedSite x)*actualMaterialTensorPullback (hActualAxialMap Ψ)
          originalMaterialSpacetimeDirections originalMaterialSpacetimeDual
          (actualHamiltonMetric p (hActualHistory f)) (hNormalizedSite x) i j+
          (1-χ (hNormalizedSite x))*b (hNormalizedSite x) i j := by
  apply original_Hamilton_row_table_readback
  · simpa only [original_Hamilton_normalized_moved_site] using hX
  · simpa only [original_Hamilton_actual_normalized_moved_history] using hL
  · simpa only [original_Hamilton_actual_normalized_moved_history] using hU

#print axioms original_Hamilton_normalized_moved_site
#print axioms original_Hamilton_actual_normalized_moved_history
#print axioms original_Hamilton_moved_normalized_same_mask_collar
#print axioms original_Hamilton_normalized_table_physical_row
end SAQG.Sections.Gravity.Smooth9.RingMask
