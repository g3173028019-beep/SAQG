import Gravity.Section27RectangularPoincare
import Gravity.Section27CapCoercivity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! True local Poincaré estimate for rectangles in an original rounded
cap, integrated against the measured metric determinant and the actual
inverse form. A global screen inequality still requires a finite
overlap-chain assembly. -/
namespace SAQG.Full.Gravity.ProductScreen.LocalPoincare

open Set MeasureTheory intervalIntegral
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def rectInt (a b c d : ℝ) (f : ℝ×ℝ→ℝ) : ℝ :=
  ∫ y in c..d,∫ x in a..b,f (x,y)

def rectDomain (a b c d : ℝ) : Set (ℝ×ℝ) :=
  Ioc a b ×ˢ Ioc c d

private theorem rect_integrable {a b c d : ℝ} (f : ℝ×ℝ→ℝ) (hf : Continuous f) :
    IntegrableOn f (rectDomain a b c d) :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem rectInt_eq_setIntegral {a b c d : ℝ} (hab : a≤b) (hcd : c≤d)
    (f : ℝ×ℝ→ℝ) (hf : Continuous f) :
    rectInt a b c d f=∫ z in rectDomain a b c d,f z := by
  have H : IntegrableOn f (Ioc a b ×ˢ Ioc c d) := rect_integrable f hf
  have H' : IntegrableOn (Function.uncurry (fun x y=>f (x,y))) (uIoc a b ×ˢ uIoc c d) := by
    rw [uIoc_of_le hab,uIoc_of_le hcd]
    exact H
  rw [rectInt, ←intervalIntegral_intervalIntegral_swap H',
    intervalIntegral.integral_of_le hab]
  simp_rw [intervalIntegral.integral_of_le hcd]
  rw [rectDomain,Measure.volume_eq_prod,setIntegral_prod _ H]

theorem actual_cap_weighted_box_integral {a b c d : ℝ} (hab : a≤b) (hcd : c≤d)
    (hsub : rectDomain a b c d ⊆ capAreaDisk) (f : ℝ×ℝ→ℝ) (hf : Continuous f) :
    (∫ z in rectDomain a b c d,f z ∂capAreaCartesian)=
      rectInt a b c d (fun z=>concreteCapAreaWeight z*f z) := by
  have hB : MeasurableSet (rectDomain a b c d) := measurableSet_Ioc.prod measurableSet_Ioc
  unfold capAreaCartesian
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (s:=rectDomain a b c d)
    (μ:=(volume.restrict capAreaDisk))
    actual_cartesian_cap_area_weight_continuous.measurable.ennreal_ofReal
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)) f hB,
    Measure.restrict_restrict_of_subset hsub]
  have hw (z : ℝ×ℝ) : 0≤concreteCapAreaWeight z := Real.sqrt_nonneg _
  simp only [ENNReal.toReal_ofReal (hw _),smul_eq_mul]
  exact (rectInt_eq_setIntegral hab hcd _
    (actual_cartesian_cap_area_weight_continuous.mul hf)).symm

private theorem rectInt_mono
    {a b c d : ℝ} (hab : a≤b) (hcd : c≤d)
    (f g : ℝ×ℝ→ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ z∈rectDomain a b c d, f z≤g z) :
    rectInt a b c d f≤rectInt a b c d g := by
  rw [rectInt_eq_setIntegral hab hcd _ hf,rectInt_eq_setIntegral hab hcd _ hg]
  exact setIntegral_mono_on (rect_integrable f hf) (rect_integrable g hg)
    (measurableSet_Ioc.prod measurableSet_Ioc) hfg

private theorem rectInt_const_mul
    (a b c d K : ℝ) (f : ℝ×ℝ→ℝ) :
    rectInt a b c d (fun z=>K*f z) = K*rectInt a b c d f := by
  unfold rectInt
  simp_rw [intervalIntegral.integral_const_mul]

private theorem rectInt_nonneg
    {a b c d : ℝ} (hab : a≤b) (hcd : c≤d) (f : ℝ×ℝ→ℝ) (h : ∀ z, 0≤f z) :
    0≤rectInt a b c d f :=
  integral_nonneg_of_forall hcd (fun y=>integral_nonneg_of_forall hab (fun x=>h (x,y)))

private theorem rectInt_add
    {a b c d : ℝ} (hab : a≤b) (hcd : c≤d)
    (f g : ℝ×ℝ→ℝ) (hf : Continuous f) (hg : Continuous g) :
    rectInt a b c d (fun z=>f z+g z)=rectInt a b c d f+rectInt a b c d g := by
  change rectInt a b c d (f+g)=rectInt a b c d f+rectInt a b c d g
  rw [rectInt_eq_setIntegral hab hcd _ (hf.add hg),rectInt_eq_setIntegral hab hcd _ hf,
    rectInt_eq_setIntegral hab hcd _ hg]
  exact integral_add (rect_integrable f hf) (rect_integrable g hg)

attribute [local irreducible] actualCapInverseEnergy concreteCapAreaWeight in
/-- Exact source cap measure, actual covariant derivative energy and
local rectangle mean. There is no surrogate unweighted inverse matrix. -/
theorem actual_measured_cap_rectangular_poincare
    {a b c d : ℝ} (hab : a<b) (hcd : c<d)
    (hsub : rectDomain a b c d ⊆ capAreaDisk)
    (f gx gy : ℝ×ℝ→ℝ) (hf : Continuous f) (hgx : Continuous gx) (hgy : Continuous gy)
    (hDx : ∀ x∈Icc a b, ∀ y∈Icc c d, HasDerivAt (fun z=>f (z,y)) (gx (x,y)) x)
    (hDy : ∀ x∈Icc a b, ∀ y∈Icc c d, HasDerivAt (fun z=>f (x,z)) (gy (x,y)) y) :
    (∫ z in rectDomain a b c d,(f z-rectangleMean a b c d f)^2 ∂capAreaCartesian) ≤
      4*max ((b-a)^2) ((d-c)^2)*
        (∫ z in rectDomain a b c d,actualCapInverseEnergy z (gx z,gy z) ∂capAreaCartesian) := by
  let m := rectangleMean a b c d f
  let K := max ((b-a)^2) ((d-c)^2)
  let T (z : ℝ×ℝ) := (f z-m)^2
  let X (z : ℝ×ℝ) := (gx z)^2
  let Y (z : ℝ×ℝ) := (gy z)^2
  let Q (z : ℝ×ℝ) := actualCapInverseEnergy z (gx z,gy z)
  let ρ := concreteCapAreaWeight
  have hT : Continuous T := (hf.sub continuous_const).pow 2
  have hX : Continuous X := hgx.pow 2
  have hY : Continuous Y := hgy.pow 2
  have hQ : Continuous Q := by
    have hArg : Continuous (fun z : ℝ×ℝ => (z,(gx z,gy z))) :=
      continuous_id.prodMk (hgx.prodMk hgy)
    exact actual_cap_inverse_energy_continuous.comp hArg
  have hρ : Continuous ρ := actual_cartesian_cap_area_weight_continuous
  have hK : 0≤K := (sq_nonneg (b-a)).trans (le_max_left _ _)
  have h1 := rectInt_mono hab.le hcd.le (fun z=>ρ z*T z) T (hρ.mul hT) hT
    (fun z _ => by
      dsimp [ρ]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (actual_cartesian_cap_area_weight_bounds z).2 (sq_nonneg (f z-m)))
  have h2 : rectInt a b c d T≤
      2*(b-a)^2*rectInt a b c d X+2*(d-c)^2*rectInt a b c d Y :=
    actual_rectangle_poincare hab hcd f gx gy hf hgx hgy hDx hDy
  have hx0 := rectInt_nonneg hab.le hcd.le X (fun z=>sq_nonneg (gx z))
  have hy0 := rectInt_nonneg hab.le hcd.le Y (fun z=>sq_nonneg (gy z))
  have hx := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left ((b-a)^2) ((d-c)^2)) (by norm_num : (0:ℝ)≤2)) hx0
  have hy := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right ((b-a)^2) ((d-c)^2)) (by norm_num : (0:ℝ)≤2)) hy0
  have h3 : rectInt a b c d T≤2*K*rectInt a b c d (fun z=>X z+Y z) := by
    rw [rectInt_add hab.le hcd.le X Y hX hY,mul_add]
    exact h2.trans (add_le_add hx hy)
  have h4 : rectInt a b c d (fun z=>X z+Y z)≤2*rectInt a b c d (fun z=>ρ z*Q z) := by
    rw [←rectInt_const_mul]
    exact rectInt_mono hab.le hcd.le _ _ (hX.add hY) ((hρ.mul hQ).const_mul _) (fun z _=>by
      have h := actual_cap_density_weighted_inverse_ellipticity z (gx z,gy z)
      change X z+Y z≤2*(ρ z*Q z)
      change (1/2:ℝ)*(X z+Y z)≤ρ z*Q z at h
      linarith only [h])
  change (∫ z in rectDomain a b c d,T z ∂capAreaCartesian)≤
    4*K*(∫ z in rectDomain a b c d,Q z ∂capAreaCartesian)
  rw [actual_cap_weighted_box_integral hab.le hcd.le hsub _ hT,
    actual_cap_weighted_box_integral hab.le hcd.le hsub _ hQ]
  calc
    rectInt a b c d (fun z=>ρ z*T z)≤rectInt a b c d T := h1
    _ ≤ 2*K*(2*rectInt a b c d (fun z=>ρ z*Q z)) :=
      h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    _ = _ := by ring

#print axioms rectInt_eq_setIntegral
#print axioms actual_cap_weighted_box_integral
#print axioms actual_measured_cap_rectangular_poincare
end
end SAQG.Full.Gravity.ProductScreen.LocalPoincare
