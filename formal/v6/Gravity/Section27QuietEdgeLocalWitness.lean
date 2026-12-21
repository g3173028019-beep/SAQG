import Gravity.Section27QuietEdgePoincare

/-! Genuine chart and actual small open-box witness for every selected
non-vertex flat wedge point away from all four cap cutoffs. This does
not select or assume a global finite cover. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set MeasureTheory Topology
namespace SAQG.Full.Gravity.ProductScreen.EdgeChart

open LocalPoincare
local instance : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance : BorelSpace FourCoreScreen := ⟨rfl⟩

private theorem exact_original_sheet_rep (sheet : Bool) (q : Rect 8 8) :
    concreteFlatSheet sheet (q.1.val,q.2.val)=Quotient.mk (rectangleSeam 8 8) (sheet,q) := by
  unfold concreteFlatSheet
  apply Quotient.sound
  refine ⟨Prod.ext (Subtype.ext ?_) (Subtype.ext ?_),Or.inl rfl⟩
  · change max (-8:ℝ) (min 8 q.1.val)=q.1.val
    rw [min_eq_right q.1.property.2,max_eq_right q.1.property.1]
  · change max (-8:ℝ) (min 8 q.2.val)=q.2.val
    rw [min_eq_right q.2.property.2,max_eq_right q.2.property.1]

theorem actual_edge_wedge_point_right_inverse (axis side : Bool) (p : FourCoreScreen)
    (hp : p∈edgeWedge axis side) :
    edgeCoords axis p∈physicalEdgeDiamond ∧ edgeIntoQuiet axis side (edgeCoords axis p)=p := by
  revert hp
  refine Quotient.inductionOn p ?_
  rintro ⟨sheet,q⟩
  rw [←exact_original_sheet_rep sheet q]
  intro hp
  obtain ⟨hh,hd,hN⟩ := actual_edge_wedge_native_roundtrip axis side sheet
    (q.1.val,q.2.val) ⟨q.1.property,q.2.property⟩ hp
  refine ⟨hd,?_⟩
  rw [edgeIntoQuiet_on_half axis side sheet _ hh,hN]

theorem actual_edge_coordinates_safe_of_exterior
    (axis side : Bool) (p : FourCoreScreen) (hp : p∈edgeWedge axis side)
    (hE : p∈quietExterior) : edgeCoords axis p∈safeEdgeDomain axis side := by
  obtain ⟨hD,hR⟩ := actual_edge_wedge_point_right_inverse axis side p hp
  refine ⟨hD,?_⟩
  change edgeIntoQuiet axis side (edgeCoords axis p)∈quietExterior
  rwa [hR]

theorem actual_safe_edge_coordinates_into_region
    (axis side : Bool) {B : Set (ℝ×ℝ)} (hB : B⊆safeEdgeDomain axis side)
    (z : ℝ×ℝ) (hz : z∈B) :
    edgeIntoQuiet axis side z ∈ quietEdgeRegion axis side B := by
  obtain ⟨hD,hE⟩ := hB hz
  have hW : edgeIntoQuiet axis side z∈edgeWedge axis side := by
    by_cases h : 0≤z.2
    · have hp : z∈closedHalfEdge true := by simpa [closedHalfEdge,sheetSign] using h
      rw [edgeIntoQuiet_on_half axis side true z hp]
      exact (actual_edge_half_wedge_coords axis side true z hD hp).1
    · have hn : z∈closedHalfEdge false := by
        simpa [closedHalfEdge,sheetSign] using (lt_of_not_ge h).le
      rw [edgeIntoQuiet_on_half axis side false z hn]
      exact (actual_edge_half_wedge_coords axis side false z hD hn).1
  refine ⟨hW,?_,hE⟩
  change edgeCoords axis (edgeIntoQuiet axis side z)∈B
  rwa [actual_edge_coords_pullback axis side z hD]

def original_quiet_edge_chart_homeomorphism
    (axis side : Bool) (B : Set (ℝ×ℝ)) (hB : B⊆safeEdgeDomain axis side) :
    (quietEdgeRegion axis side B) ≃ₜ B where
  toFun p := ⟨edgeCoords axis p.val,p.property.2.1⟩
  invFun z := ⟨edgeIntoQuiet axis side z.val,actual_safe_edge_coordinates_into_region axis side hB
    z.val z.property⟩
  left_inv p := Subtype.ext (actual_edge_wedge_point_right_inverse axis side p.val p.property.1).2
  right_inv z := Subtype.ext (actual_edge_coords_pullback axis side z.val (hB z.property).1)
  continuous_toFun := (Continuous.comp (edgeCoords_continuous axis) continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    (Continuous.comp (edgeIntoQuiet_continuous axis side) continuous_subtypeVal).subtype_mk _

/-- Cartesian open-box patch with positive margins on both coordinates.
The larger closed energy rectangle still lies in the proved safe domain,
which is exactly the local input demanded by compact refinement. -/
theorem original_quiet_edge_point_open_rectangle
    (axis side : Bool) (p : FourCoreScreen)
    (hW : p∈edgeWedge axis side) (hE : p∈quietExterior) :
    ∃ a b c d : ℝ, a<b ∧ c<d ∧
      p∈quietEdgeRegion axis side (Ioo a b ×ˢ Ioo c d) ∧
      (Icc a b ×ˢ Icc c d)⊆safeEdgeDomain axis side := by
  let z := edgeCoords axis p
  have hz : z∈safeEdgeDomain axis side := actual_edge_coordinates_safe_of_exterior axis side p hW hE
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp (safeEdgeDomain_open axis side) z hz
  let r := ε/2
  have hr : 0<r := by dsimp [r]; linarith only [hε]
  have hrε : r<ε := by dsimp [r]; linarith only [hε]
  refine ⟨z.1-r,z.1+r,z.2-r,z.2+r,by linarith only [hr],by linarith only [hr],?_,?_⟩
  · refine ⟨hW,?_,hE⟩
    change z∈Ioo (z.1-r) (z.1+r) ×ˢ Ioo (z.2-r) (z.2+r)
    exact ⟨⟨by linarith only [hr],by linarith only [hr]⟩,
      ⟨by linarith only [hr],by linarith only [hr]⟩⟩
  · rintro w ⟨hw₁,hw₂⟩
    apply hBall
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    simp only [Real.dist_eq]
    have H₁ : |w.1-z.1|≤r := abs_le.mpr
      ⟨by linarith only [hw₁.1],by linarith only [hw₁.2]⟩
    have H₂ : |w.2-z.2|≤r := abs_le.mpr
      ⟨by linarith only [hw₂.1],by linarith only [hw₂.2]⟩
    exact ⟨H₁.trans_lt hrε,H₂.trans_lt hrε⟩

#print axioms actual_edge_wedge_point_right_inverse
#print axioms actual_edge_coordinates_safe_of_exterior
#print axioms original_quiet_edge_chart_homeomorphism
#print axioms original_quiet_edge_point_open_rectangle

end SAQG.Full.Gravity.ProductScreen.EdgeChart
