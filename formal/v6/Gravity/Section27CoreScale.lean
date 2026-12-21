import Gravity.Section27RadialGeometry
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Actual scale dilation of the same material distribution, including
its unit normalization, exact polar radius and inverse-square curvature.
This is the regime statement of lines 7523–7527, not a derived material
confining force. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Set MeasureTheory
namespace SAQG.Full.Gravity.ProductScreen

def stretchWeight (w : ℝ→ℝ) (L v : ℝ) : ℝ := w (v/L)/L

theorem actual_stretched_core_area (w : ℝ→ℝ) (L : ℝ) (hL : L≠0) (ρ : ℝ) :
    coreArea (stretchWeight w L) ρ=coreArea w (ρ/L) := by
  unfold coreArea stretchWeight
  rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_div w hL,zero_div]
  simp only [smul_eq_mul]
  field_simp [hL]

def scaledProfile (W : Profile) (L : ℝ) (hL : 0<L) : Profile where
  w := stretchWeight W.w L
  smooth := (W.smooth.comp (continuous_id.div_const L)).div_const L
  nonneg := fun v=>div_nonneg (W.nonneg (v/L)) hL.le
  a := L*W.a
  b := L*W.b
  apos := mul_pos hL W.apos
  hab := mul_le_mul_of_nonneg_left W.hab hL.le
  quiet_before := by
    intro v hv
    unfold stretchWeight
    rw [W.quiet_before (v/L) ((div_le_iff₀ hL).2 (by simpa [mul_comm] using hv)),zero_div]
  quiet_after := by
    intro v hv
    unfold stretchWeight
    rw [W.quiet_after (v/L) ((le_div_iff₀ hL).2 (by simpa [mul_comm] using hv)),zero_div]
  unit := by
    rw [actual_stretched_core_area W.w L hL.ne']
    have h : L*W.b/L=W.b := by field_simp [hL.ne']
    rw [h,W.unit]

theorem actual_stretched_core_radius (w : ℝ→ℝ) (L c ρ : ℝ) (hL : L≠0) :
    coreRadius (stretchWeight w L) c ρ=L*coreRadius w c (ρ/L) := by
  unfold coreRadius
  have he : (fun v => (ρ-v)*stretchWeight w L v)=(fun v=>(ρ/L-v/L)*w (v/L)) := by
    funext v
    unfold stretchWeight
    field_simp [hL] <;> ring
  simp_rw [he]
  have h := intervalIntegral.integral_comp_div (fun v=>(ρ/L-v)*w v) (a:=0) (b:=ρ) hL
  simp only [zero_div,smul_eq_mul] at h
  rw [h]
  field_simp [hL]
  <;> ring

theorem actual_broad_core_curvature (W : Profile) (L c ρ : ℝ)
    (hL : 0<L) (hc : 0≤c) (hc1 : c<1) (hρ : 0<ρ) :
    radialGaussian (coreRadius (scaledProfile W L hL).w c) (L*ρ) =
      radialGaussian (coreRadius W.w c) ρ/L^2 := by
  have hW := actual_core_gaussian_density W c ρ hc hc1 hρ
  have hg := actual_core_gaussian_density (scaledProfile W L hL) c (L*ρ) hc hc1 (mul_pos hL hρ)
  have hR := actual_stretched_core_radius W.w L c (L*ρ) hL.ne'
  have he : L*ρ/L=ρ := by field_simp [hL.ne']
  rw [he] at hR
  change radialGaussian (coreRadius W.w c) ρ *
    coreRadius W.w c ρ=c*W.w ρ at hW
  change radialGaussian (coreRadius (stretchWeight W.w L) c) (L*ρ) *
    coreRadius (stretchWeight W.w L) c (L*ρ)=c*stretchWeight W.w L (L*ρ) at hg
  rw [hR,stretchWeight,he] at hg
  have hS := (core_positive_radius W c ρ hc hc1 hρ).ne'
  apply (eq_div_iff (pow_ne_zero _ hL.ne')).2
  apply (mul_right_inj' hS).mp
  field_simp [hL.ne'] at hg
  change coreRadius W.w c ρ*(radialGaussian (coreRadius (stretchWeight W.w L) c) (L*ρ)*L^2) =
    coreRadius W.w c ρ*radialGaussian (coreRadius W.w c) ρ
  linear_combination hg-hW

theorem smooth_material_gives_smooth_core_radius (w : ℝ→ℝ) (c : ℝ)
    (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (coreRadius w c) := by
  have hArea : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (coreArea w) := by
    apply contDiff_infty_iff_deriv.mpr
    have hC := hw.continuous
    have h (x : ℝ) : HasDerivAt (coreArea w) (w x) x :=
      intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable _ _)
        hC.aestronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt
    refine ⟨(fun x=>(h x).differentiableAt),?_⟩
    rw [show deriv (coreArea w)=w from funext fun x=>(h x).deriv]
    exact hw
  apply contDiff_infty_iff_deriv.mpr
  have h := core_radius_first hw.continuous c
  refine ⟨(fun x=>(h x).differentiableAt),?_⟩
  rw [show deriv (coreRadius w c)=(fun r=>1-c*coreArea w r) from funext fun r=>(h r).deriv]
  exact ContDiff.sub contDiff_const (ContDiff.mul contDiff_const hArea)

#print axioms actual_stretched_core_area
#print axioms actual_stretched_core_radius
#print axioms actual_broad_core_curvature
#print axioms smooth_material_gives_smooth_core_radius
end SAQG.Full.Gravity.ProductScreen
