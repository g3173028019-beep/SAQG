import Gravity.Section27QuietEdgeArea
import Gravity.Section27MeasuredCapPoincare
import Gravity.Section27ConcreteFlatFields

/-! Main local estimate on an original unfolded flat two-sheet edge
of the actual quiet screen. This uses one rectangular mean, not two
independent sheet means, and the physical area sewing from QuietEdgeArea. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Set MeasureTheory Topology
namespace SAQG.Full.Gravity.ProductScreen.EdgeChart

open LocalPoincare
local instance : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance : BorelSpace FourCoreScreen := ⟨rfl⟩

def edgeNativeVelocity (axis side sheet : Bool) (v : ℝ×ℝ) : ℝ×ℝ :=
  axisSwap axis (v.1,-(sheetSign side*sheetSign sheet*v.2))

theorem actual_edge_native_exact_increment (axis side sheet : Bool) (z v : ℝ×ℝ) :
    edgeNative axis side sheet (z+v)-edgeNative axis side sheet z=
      edgeNativeVelocity axis side sheet v := by
  cases axis <;> apply Prod.ext <;>
    simp [edgeNative,edgeNativeVelocity,axisSwap] <;> ring

theorem actual_edge_native_Fields_energy (axis side sheet : Bool) (v : ℝ×ℝ) :
    let p := edgeNativeVelocity axis side sheet v
    dirichletQuad (concreteFlatH 0 0) (concreteFlatH 0 1) (concreteFlatH 1 1) p.1 p.2=
      dirichletQuad (concreteFlatH 0 0) (concreteFlatH 0 1) (concreteFlatH 1 1) v.1 v.2 := by
  cases axis <;> cases side <;> cases sheet <;>
    norm_num [edgeNativeVelocity,axisSwap,dirichletQuad,concreteFlatH,sheetSign,Fin.ext_iff] <;>
    ring

theorem actual_edge_coords_pullback (axis side : Bool) (z : ℝ×ℝ)
    (hz : z∈physicalEdgeDiamond) :
    edgeCoords axis (edgeIntoQuiet axis side z)=z := by
  by_cases h : 0≤z.2
  · have hh : z∈closedHalfEdge true := by simpa [closedHalfEdge,sheetSign] using h
    rw [edgeIntoQuiet_on_half axis side true z hh]
    exact (actual_edge_half_wedge_coords axis side true z hz hh).2
  · have hh : z∈closedHalfEdge false := by
      simpa [closedHalfEdge,sheetSign] using (lt_of_not_ge h).le
    rw [edgeIntoQuiet_on_half axis side false z hh]
    exact (actual_edge_half_wedge_coords axis side false z hz hh).2

def actualEdgePull (axis side : Bool) (H : FourCoreScreen→ℝ) (z : ℝ×ℝ) : ℝ :=
  H (edgeIntoQuiet axis side z)

def actualEdgeRegionEnergy (axis : Bool) (gx gy : ℝ×ℝ→ℝ) (p : FourCoreScreen) : ℝ :=
  let z := edgeCoords axis p
  dirichletQuad (concreteFlatH 0 0) (concreteFlatH 0 1) (concreteFlatH 1 1) (gx z) (gy z)

theorem actual_edge_energy_cartesian (axis : Bool) (gx gy : ℝ×ℝ→ℝ) (p : FourCoreScreen) :
    actualEdgeRegionEnergy axis gx gy p=(gx (edgeCoords axis p))^2+(gy (edgeCoords axis p))^2 := by
  norm_num [actualEdgeRegionEnergy,dirichletQuad,concreteFlatH,Fin.ext_iff]

theorem actual_edge_region_energy_measurable
    (axis : Bool) (gx gy : ℝ×ℝ→ℝ) (hgx : Continuous gx) (hgy : Continuous gy) :
    Measurable (actualEdgeRegionEnergy axis gx gy) := by
  have H : Continuous (fun p => (gx (edgeCoords axis p))^2+(gy (edgeCoords axis p))^2) :=
    ((hgx.comp (edgeCoords_continuous axis)).pow 2).add
      ((hgy.comp (edgeCoords_continuous axis)).pow 2)
  rw [funext (actual_edge_energy_cartesian axis gx gy)]
  exact H.measurable

/-- Same quiet quotient H, same cofactor of the native flat Fields and
same original quiet area on one actual unfolded rectangle. The rectangle
may cross the true identified edge; it stays away from cap cutoffs. -/
theorem original_quiet_unfolded_edge_poincare
    (axis side : Bool) {a b c d : ℝ} (hab : a<b) (hcd : c<d)
    (hsub : rectDomain a b c d⊆safeEdgeDomain axis side)
    (H : FourCoreScreen→ℝ) (hH : Continuous H)
    (gx gy : ℝ×ℝ→ℝ) (hgx : Continuous gx) (hgy : Continuous gy)
    (hDx : ∀ x∈Icc a b, ∀ y∈Icc c d,
      HasDerivAt (fun z=>actualEdgePull axis side H (z,y)) (gx (x,y)) x)
    (hDy : ∀ x∈Icc a b, ∀ y∈Icc c d,
      HasDerivAt (fun z=>actualEdgePull axis side H (x,z)) (gy (x,y)) y) :
    let m := rectangleMean a b c d (actualEdgePull axis side H)
    let B := quietEdgeRegion axis side (rectDomain a b c d)
    (∫ x in B,(H x-m)^2 ∂actualFourCoreQuietArea) ≤
      2*max ((b-a)^2) ((d-c)^2)*
        (∫ x in B,actualEdgeRegionEnergy axis gx gy x ∂actualFourCoreQuietArea) := by
  dsimp only
  let f := actualEdgePull axis side H
  let m := rectangleMean a b c d f
  let D := rectDomain a b c d
  let B := quietEdgeRegion axis side D
  let X (z : ℝ×ℝ) := (gx z)^2
  let Y (z : ℝ×ℝ) := (gy z)^2
  let T (z : ℝ×ℝ) := (f z-m)^2
  have hB : MeasurableSet D := measurableSet_Ioc.prod measurableSet_Ioc
  have hf : Continuous f := hH.comp (edgeIntoQuiet_continuous axis side)
  have hT : Continuous T := (hf.sub continuous_const).pow 2
  have hH0 : Measurable (fun x : FourCoreScreen=>(H x-m)^2) :=
    ((hH.sub continuous_const).pow 2).measurable
  have hE := actual_edge_region_energy_measurable axis gx gy hgx hgy
  have heInt :
      (∫ z in D,actualEdgeRegionEnergy axis gx gy (edgeIntoQuiet axis side z))=(∫ z in D,X z+Y z) := by
    apply setIntegral_congr_fun hB
    intro z hz
    change actualEdgeRegionEnergy axis gx gy (edgeIntoQuiet axis side z)=X z+Y z
    rw [actual_edge_energy_cartesian,actual_edge_coords_pullback axis side z (hsub hz).1]
  change (∫ x in B,(H x-m)^2 ∂actualFourCoreQuietArea) ≤
    _*(∫ x in B,actualEdgeRegionEnergy axis gx gy x ∂actualFourCoreQuietArea)
  rw [actual_quiet_edge_integral_transport axis side hB hsub _ hH0,
    actual_quiet_edge_integral_transport axis side hB hsub _ hE,heInt]
  have hX : Continuous X := hgx.pow 2
  have hY : Continuous Y := hgy.pow 2
  have hD : D⊆Icc a b×ˢ Icc c d := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hIX : IntegrableOn X D :=
    (hX.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hD
  have hIY : IntegrableOn Y D :=
    (hY.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hD
  rw [integral_add hIX hIY]
  have H0 : rectInt a b c d T≤
      2*(b-a)^2*rectInt a b c d X+2*(d-c)^2*rectInt a b c d Y :=
    actual_rectangle_poincare hab hcd f gx gy hf hgx hgy hDx hDy
  rw [rectInt_eq_setIntegral hab.le hcd.le T hT,rectInt_eq_setIntegral hab.le hcd.le X hX,
    rectInt_eq_setIntegral hab.le hcd.le Y hY] at H0
  have Hx : 0≤∫ z in D,X z := integral_nonneg (fun z=>sq_nonneg (gx z))
  have Hy : 0≤∫ z in D,Y z := integral_nonneg (fun z=>sq_nonneg (gy z))
  rw [mul_add]
  exact H0.trans
    (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) Hx)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) Hy))

#print axioms actual_edge_native_exact_increment
#print axioms actual_edge_native_Fields_energy
#print axioms actual_edge_coords_pullback
#print axioms actual_edge_region_energy_measurable
#print axioms original_quiet_unfolded_edge_poincare

end SAQG.Full.Gravity.ProductScreen.EdgeChart
