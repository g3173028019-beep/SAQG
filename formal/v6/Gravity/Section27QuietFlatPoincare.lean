import Gravity.Section27FlatIntegralTransport
import Gravity.Section27MeasuredCapPoincare
import Gravity.Section27ConcreteFlatFields

/-! Local flat exterior rectangle estimate on the source quiet quotient.
The tensor is Geometry's native flat Fields inverse and the measure is
the original finite quiet area, not an independent screen copy. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set MeasureTheory Topology
namespace SAQG.Full.Gravity.ProductScreen.LocalPoincare

local instance : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance : BorelSpace FourCoreScreen := ⟨rfl⟩

def actualFlatPull (s : Bool) (H : FourCoreScreen→ℝ) (z : ℝ×ℝ) : ℝ :=
  H (concreteFlatSheet s z)

def actualFlatRegionEnergy (gx gy : ℝ×ℝ→ℝ) (x : FourCoreScreen) : ℝ :=
  let z := actualFlatCoords x
  dirichletQuad (concreteFlatH 0 0) (concreteFlatH 0 1) (concreteFlatH 1 1) (gx z) (gy z)

theorem actual_flat_area_energy_cartesian (gx gy : ℝ×ℝ→ℝ) (x : FourCoreScreen) :
    actualFlatRegionEnergy gx gy x=(gx (actualFlatCoords x))^2+(gy (actualFlatCoords x))^2 := by
  norm_num [actualFlatRegionEnergy,dirichletQuad,concreteFlatH,Fin.ext_iff]

theorem actual_flat_area_energy_measurable (gx gy : ℝ×ℝ→ℝ)
    (hgx : Continuous gx) (hgy : Continuous gy) :
    Measurable (actualFlatRegionEnergy gx gy) := by
  have H : Continuous (fun x => (gx (actualFlatCoords x))^2+(gy (actualFlatCoords x))^2) :=
    ((hgx.comp actual_flat_coords_continuous).pow 2).add
      ((hgy.comp actual_flat_coords_continuous).pow 2)
  have he := funext (actual_flat_area_energy_cartesian gx gy)
  rw [he]
  exact H.measurable

/-- Variance over an actual flat exterior patch, with the source flat
inverse from actualConcreteFlatFields and the same source quiet area.
This version excludes both the cap cutoff and the opposite sheet. -/
theorem original_quiet_flat_region_poincare
    (s : Bool) {a b c d : ℝ} (hab : a<b) (hcd : c<d)
    (hsub : rectDomain a b c d⊆flatAreaExterior s∩strictFlatBox)
    (H : FourCoreScreen→ℝ) (hH : Continuous H)
    (gx gy : ℝ×ℝ→ℝ) (hgx : Continuous gx) (hgy : Continuous gy)
    (hDx : ∀ x∈Icc a b, ∀ y∈Icc c d,
      HasDerivAt (fun z=>actualFlatPull s H (z,y)) (gx (x,y)) x)
    (hDy : ∀ x∈Icc a b, ∀ y∈Icc c d,
      HasDerivAt (fun z=>actualFlatPull s H (x,z)) (gy (x,y)) y) :
    let m := rectangleMean a b c d (actualFlatPull s H)
    let B := actualFlatRegion s (rectDomain a b c d)
    (∫ x in B,(H x-m)^2 ∂actualFourCoreQuietArea) ≤
      2*max ((b-a)^2) ((d-c)^2)*
        (∫ x in B,actualFlatRegionEnergy gx gy x ∂actualFourCoreQuietArea) := by
  dsimp only
  let f := actualFlatPull s H
  let m := rectangleMean a b c d f
  let D := rectDomain a b c d
  let B := actualFlatRegion s D
  let X (z : ℝ×ℝ) := (gx z)^2
  let Y (z : ℝ×ℝ) := (gy z)^2
  let T (z : ℝ×ℝ) := (f z-m)^2
  have hB : MeasurableSet D := measurableSet_Ioc.prod measurableSet_Ioc
  have hf : Continuous f := hH.comp (actual_concrete_flat_sheet_continuous s)
  have hT : Continuous T := (hf.sub continuous_const).pow 2
  have hH0 : Measurable (fun x : FourCoreScreen=>(H x-m)^2) :=
    ((hH.sub continuous_const).pow 2).measurable
  have hE := actual_flat_area_energy_measurable gx gy hgx hgy
  have heInt :
      (∫ z in D,actualFlatRegionEnergy gx gy (concreteFlatSheet s z))=(∫ z in D,X z+Y z) := by
    apply setIntegral_congr_fun hB
    intro z hz
    change actualFlatRegionEnergy gx gy (concreteFlatSheet s z)=X z+Y z
    rw [actual_flat_area_energy_cartesian,actual_flat_coords_roundtrip s z (hsub hz).1.1]
  change (∫ x in B,(H x-m)^2 ∂actualFourCoreQuietArea) ≤
    _*(∫ x in B,actualFlatRegionEnergy gx gy x ∂actualFourCoreQuietArea)
  rw [actual_quiet_flat_integral_transport s hB hsub _ hH0,
    actual_quiet_flat_integral_transport s hB hsub _ hE,heInt]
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

#print axioms actual_flat_area_energy_cartesian
#print axioms actual_flat_area_energy_measurable
#print axioms original_quiet_flat_region_poincare

end SAQG.Full.Gravity.ProductScreen.LocalPoincare
