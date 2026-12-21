import Gravity.Section27ConcreteProfile
import Gravity.Section27Specimen

/-! Actual bounded radial weld of the prepared round cap into a flat
doubled-rectangle corner. Its collar is the physical circumferential
matching shift, not an arbitrary interpolation, and its interior and
centre are valid topological radius coordinates. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology
namespace SAQG.Full.Gravity.ProductScreen

def concreteWeldIntercept : ℝ := coreMoment actualSmoothUnitCore.w 3

theorem concreteWeldIntercept_bounds : 0≤concreteWeldIntercept ∧ concreteWeldIntercept≤3 := by
  constructor
  · unfold concreteWeldIntercept coreMoment
    exact intervalIntegral.integral_nonneg (by norm_num)
      (fun v hv=>mul_nonneg hv.1 (actualSmoothUnitCore.nonneg v))
  · have hc := actualSmoothUnitCore.smooth
    have h₀ := (continuous_id.mul hc).intervalIntegrable (μ:=volume) 0 3
    have h₁ := (hc.const_mul 3).intervalIntegrable (μ:=volume) 0 3
    have hi := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤3) h₀ h₁
      (fun v hv=>mul_le_mul_of_nonneg_right hv.2 (actualSmoothUnitCore.nonneg v))
    rw [intervalIntegral.integral_const_mul] at hi
    change concreteWeldIntercept≤3*coreArea actualSmoothUnitCore.w actualSmoothUnitCore.b at hi
    rwa [actualSmoothUnitCore.unit,mul_one] at hi

def concreteWeldRadius (ρ : ℝ) : ℝ :=
  ρ+concreteWeldIntercept*Real.smoothTransition (ρ-1)

theorem concreteWeldRadius_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) concreteWeldRadius :=
  contDiff_id.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

theorem concreteWeldRadius_increasing : StrictMono concreteWeldRadius := by
  intro ρ σ h
  have ht := Real.smoothTransition.monotone (show ρ-1≤σ-1 by linarith)
  exact add_lt_add_of_lt_of_le h
    (mul_le_mul_of_nonneg_left ht concreteWeldIntercept_bounds.1)

theorem concreteWeldRadius_interior (ρ : ℝ) (hρ : ρ≤1) :
    concreteWeldRadius ρ=ρ := by
  simp [concreteWeldRadius,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hρ)]

theorem concreteWeldRadius_collar (ρ : ℝ) (hρ : 2≤ρ) :
    concreteWeldRadius ρ=ρ+concreteWeldIntercept := by
  have h : 1≤ρ-1 := by linarith
  simp [concreteWeldRadius,Real.smoothTransition.one_of_one_le h]

theorem concreteWeldRadius_outer_bound : concreteWeldRadius 4≤7 := by
  rw [concreteWeldRadius_collar 4 (by norm_num)]
  linarith only [concreteWeldIntercept_bounds.2]

theorem concreteWeldRadius_metric_collar (ρ : ℝ) (hρ : 3≤ρ) :
    coreRadius actualSmoothUnitCore.w (1/2) ρ=concreteWeldRadius ρ/2 := by
  have hOK : actualSmoothUnitCore.b≤ρ := hρ
  have h := (core_missing_angle_and_equal_radius actualSmoothUnitCore (1/2) ρ
    (by norm_num) hOK).2.1
  rw [concreteWeldRadius_collar ρ (by linarith)]
  change coreRadius actualSmoothUnitCore.w (1/2) ρ=
    (ρ+coreMoment actualSmoothUnitCore.w actualSmoothUnitCore.b)/2
  convert h using 1 <;> ring

def actual_concrete_cap_radial_weld_homeomorphism :
    Icc (0:ℝ) 4 ≃ₜ Icc 0 (concreteWeldRadius 4) := by
  have h0 := concreteWeldRadius_interior 0 (by norm_num)
  let f : Icc (0:ℝ) 4→Icc 0 (concreteWeldRadius 4) := fun r =>
    ⟨concreteWeldRadius r.val,⟨by
      have h := concreteWeldRadius_increasing.monotone r.property.1
      rwa [h0] at h,concreteWeldRadius_increasing.monotone r.property.2⟩⟩
  have h_inj : Function.Injective f := by
    intro x y he
    exact Subtype.ext (concreteWeldRadius_increasing.injective (congrArg Subtype.val he))
  have h_surj : Function.Surjective f := by
    intro y
    have hy : y.val∈Icc (concreteWeldRadius 0) (concreteWeldRadius 4) := by
      rw [h0]; exact y.property
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤4)
      concreteWeldRadius_smooth.continuous.continuousOn hy
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  letI : CompactSpace (Icc (0:ℝ) 4) := isCompact_iff_compactSpace.mp isCompact_Icc
  let E := Equiv.ofBijective f ⟨h_inj,h_surj⟩
  apply Continuous.homeoOfEquivCompactToT2 (f:=E)
  change Continuous f
  unfold f
  apply Continuous.subtype_mk
  exact concreteWeldRadius_smooth.continuous.comp continuous_subtype_val

#print axioms concreteWeldIntercept_bounds
#print axioms concreteWeldRadius_increasing
#print axioms concreteWeldRadius_outer_bound
#print axioms concreteWeldRadius_metric_collar
#print axioms actual_concrete_cap_radial_weld_homeomorphism
end SAQG.Full.Gravity.ProductScreen
