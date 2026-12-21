import Gravity.Section27MeasuredCapPoincare
import Gravity.Section27SharedCapIntegralTransport

/-! A true local variance bound on the original quiet quotient, rather
than on an abstract rectangular measure. The integral is restricted to
the actual embedded cap region; outside values of its local trace are
irrelevant to this estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory Topology
namespace SAQG.Full.Gravity.ProductScreen.NativeBoxCap
open LocalPoincare

local instance nativeBoxCapPoincareMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance nativeBoxCapPoincareBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

def actualCapPull (v : Bool×Bool) (H : FourCoreScreen→ℝ) (z : ℝ×ℝ) : ℝ :=
  H (capCartesianToScreen v z)

def actualCapRegionEnergy (v : Bool×Bool) (gx gy : ℝ×ℝ→ℝ) (x : FourCoreScreen) : ℝ := by
  classical
  exact if hx : x∈actualQuietCapPatch v then
    let z := (actual_four_core_screen_chart v.1 v.2 ⟨x,hx⟩).val
    actualCapInverseEnergy z (gx z,gy z)
  else 0

attribute [local irreducible] actualCapInverseEnergy in
theorem actual_cap_region_energy_measurable (v : Bool×Bool) (gx gy : ℝ×ℝ→ℝ)
    (hgx : Continuous gx) (hgy : Continuous gy) :
    Measurable (actualCapRegionEnergy v gx gy) := by
  classical
  have hArg : Continuous (fun z : ℝ×ℝ=>(z,(gx z,gy z))) := continuous_id.prodMk (hgx.prodMk hgy)
  have hQ : Continuous (fun z : ℝ×ℝ=>actualCapInverseEnergy z (gx z,gy z)) :=
    actual_cap_inverse_energy_continuous.comp hArg
  have hcoord : Continuous (fun x : ResolvedCornerPatch v.1 v.2=>
      (actual_four_core_screen_chart v.1 v.2 x).val) :=
    continuous_subtypeVal.comp (actual_four_core_screen_chart v.1 v.2).continuous
  have hc : Measurable (fun x : ResolvedCornerPatch v.1 v.2 =>
      actualCapInverseEnergy ((actual_four_core_screen_chart v.1 v.2 x).val)
        (gx ((actual_four_core_screen_chart v.1 v.2 x).val), gy ((actual_four_core_screen_chart v.1 v.2 x).val))) :=
    (hQ.comp hcoord).measurable
  exact hc.dite (measurable_const (a:=0)) (actual_quiet_cap_patch_measurable v)

theorem actual_cap_region_energy_pull
    (v : Bool×Bool) (gx gy : ℝ×ℝ→ℝ) (z : ℝ×ℝ) (hz : z∈capAreaDisk) :
    actualCapRegionEnergy v gx gy (capCartesianToScreen v z)=actualCapInverseEnergy z (gx z,gy z) := by
  let p := (actual_four_core_screen_chart v.1 v.2).symm (clampCap z)
  unfold actualCapRegionEnergy
  rw [dite_eq_left (actual_cartesian_cap_lands_in_its_patch v z)]
  change actualCapInverseEnergy ((actual_four_core_screen_chart v.1 v.2 p).val)
    (gx ((actual_four_core_screen_chart v.1 v.2 p).val),
      gy ((actual_four_core_screen_chart v.1 v.2 p).val))=_
  rw [show actual_four_core_screen_chart v.1 v.2 p=clampCap z from
    (actual_four_core_screen_chart v.1 v.2).apply_symm_apply _,actual_clamp_cap_is_exact z hz]

/-- The same quotient potential, same cap density, and same source inverse
metric appear on both sides of the local §27 Poincaré estimate. -/
theorem original_quiet_cap_region_poincare
    (v : Bool×Bool) {a b c d : ℝ} (hab : a<b) (hcd : c<d)
    (hsub : rectDomain a b c d⊆capAreaDisk)
    (H : FourCoreScreen→ℝ) (hH : Continuous H)
    (gx gy : ℝ×ℝ→ℝ) (hgx : Continuous gx) (hgy : Continuous gy)
    (hDx : ∀ x∈Icc a b, ∀ y∈Icc c d,
      HasDerivAt (fun z=>actualCapPull v H (z,y)) (gx (x,y)) x)
    (hDy : ∀ x∈Icc a b, ∀ y∈Icc c d,
      HasDerivAt (fun z=>actualCapPull v H (x,z)) (gy (x,y)) y) :
    let m := rectangleMean a b c d (actualCapPull v H)
    let B := actualCapRegion v (rectDomain a b c d)
    (∫ x in B,(H x-m)^2 ∂actualFourCoreQuietArea) ≤
      4*max ((b-a)^2) ((d-c)^2)*
        (∫ x in B,actualCapRegionEnergy v gx gy x ∂actualFourCoreQuietArea) := by
  dsimp only
  let m := rectangleMean a b c d (actualCapPull v H)
  let D := rectDomain a b c d
  let B := actualCapRegion v D
  have hB : MeasurableSet D := measurableSet_Ioc.prod measurableSet_Ioc
  have hH0 : Measurable (fun x : FourCoreScreen=>(H x-m)^2) :=
    ((hH.sub continuous_const).pow 2).measurable
  have hE := actual_cap_region_energy_measurable v gx gy hgx hgy
  have heInt : (∫ z in D,actualCapRegionEnergy v gx gy (capCartesianToScreen v z) ∂capAreaCartesian)=
      (∫ z in D,actualCapInverseEnergy z (gx z,gy z) ∂capAreaCartesian) := by
    exact setIntegral_congr_fun hB (fun z hz=>actual_cap_region_energy_pull v gx gy z (hsub hz))
  change (∫ x in B,(H x-m)^2 ∂actualFourCoreQuietArea) ≤
    _*(∫ x in B,actualCapRegionEnergy v gx gy x ∂actualFourCoreQuietArea)
  rw [actual_quiet_cap_integral_transport v hB _ hH0,actual_quiet_cap_integral_transport v hB _ hE,heInt]
  exact actual_measured_cap_rectangular_poincare hab hcd hsub (actualCapPull v H) gx gy
    (hH.comp (actual_cap_cartesian_to_screen_continuous v)) hgx hgy hDx hDy

#print axioms actual_cap_region_energy_measurable
#print axioms actual_cap_region_energy_pull
#print axioms original_quiet_cap_region_poincare

end SAQG.Full.Gravity.ProductScreen.NativeBoxCap
