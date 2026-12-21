import Gravity.Section27CornerPlacement
import Gravity.Section27CapWeldDisk
import Gravity.Section27CapMetric

/-! The manuscript's actual four resolved unit cores on a particular
doubled rectangle (half-sides 8). Each of the four cap charts is a real
subspace homeomorphism of the original spherical quotient, with
disjoint support, smooth positive metric, a genuinely matched flat
collar, and its full closed cap curvature integral. -/
noncomputable section
set_option autoImplicit false
open Topology Set MeasureTheory
namespace SAQG.Full.Gravity.ProductScreen

abbrev FourCoreScreen := DoubleRect 8 8

def resolvedCutoffSquare : ℝ := (concreteWeldRadius 4)^2

abbrev ResolvedCornerPatch (s t : Bool) :=
  {p : FourCoreScreen // actual_corner_dist_sq 8 8 s t p≤resolvedCutoffSquare}

private theorem actual_cutoff_fits_original_rectangle :
    0≤resolvedCutoffSquare ∧ resolvedCutoffSquare<(8:ℝ)^2 := by
  constructor
  · exact sq_nonneg _
  · have h := concreteWeldRadius_increasing (show (0:ℝ)<4 by norm_num)
    rw [concreteWeldRadius_interior 0 (by norm_num)] at h
    unfold resolvedCutoffSquare
    exact (sq_lt_sq₀ h.le (by norm_num)).2
      (lt_of_le_of_lt concreteWeldRadius_outer_bound (by norm_num))

def actual_four_core_screen_chart (s t : Bool) :
    ResolvedCornerPatch s t ≃ₜ CornerDisc 4 :=
  (original_corner_patch_to_disk (a:=8) (b:=8) (R:=resolvedCutoffSquare)
    (by norm_num) (by norm_num) actual_cutoff_fits_original_rectangle.1
    actual_cutoff_fits_original_rectangle.2.le actual_cutoff_fits_original_rectangle.2.le s t).trans
      actual_cap_disk_to_old_corner_homeomorphism.symm

theorem actual_four_core_screen_charts_disjoint (s t s' t' : Bool) (h : s≠s' ∨ t≠t') :
    Disjoint {z : FourCoreScreen | actual_corner_dist_sq 8 8 s t z≤resolvedCutoffSquare}
      {z : FourCoreScreen | actual_corner_dist_sq 8 8 s' t' z≤resolvedCutoffSquare} :=
  actual_distinct_rectangle_core_patches_disjoint (by norm_num) (by norm_num)
    actual_cutoff_fits_original_rectangle.2 actual_cutoff_fits_original_rectangle.2 s t s' t' h

theorem actual_entire_resolved_cap_gauss_integral :
    (∫ ρ in (0:ℝ)..4, ∫ _φ in (0:ℝ)..(2*Real.pi),
      radialGaussian (coreRadius actualSmoothUnitCore.w (1/2)) ρ*
        coreRadius actualSmoothUnitCore.w (1/2) ρ)=Real.pi := by
  have hρ (ρ : ℝ) (h : ρ∈Icc (0:ℝ) 4) :
      radialGaussian (coreRadius actualSmoothUnitCore.w (1/2)) ρ*coreRadius actualSmoothUnitCore.w (1/2) ρ=
        (1/2:ℝ)*actualSmoothUnitCore.w ρ := by
    rcases h.1.eq_or_lt with h0|h0
    · subst ρ
      have hx : (0:ℝ)≤actualSmoothUnitCore.a := by norm_num [actualSmoothUnitCore]
      rw [core_exact_centre actualSmoothUnitCore (1/2) 0 le_rfl hx,
        actualSmoothUnitCore.quiet_before 0 hx,mul_zero,mul_zero]
    · exact actual_core_gaussian_density actualSmoothUnitCore (1/2) ρ (by norm_num) (by norm_num) h0
  have hg : (∫ ρ in (0:ℝ)..4, ∫ _φ in (0:ℝ)..(2*Real.pi),
      radialGaussian (coreRadius actualSmoothUnitCore.w (1/2)) ρ*
        coreRadius actualSmoothUnitCore.w (1/2) ρ)=
      ∫ ρ in (0:ℝ)..4, Real.pi*actualSmoothUnitCore.w ρ := by
    apply intervalIntegral.integral_congr
    intro ρ h
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤4)] at h
    change (∫ _φ in (0:ℝ)..(2*Real.pi),
      radialGaussian (coreRadius actualSmoothUnitCore.w (1/2)) ρ*
        coreRadius actualSmoothUnitCore.w (1/2) ρ)=Real.pi*actualSmoothUnitCore.w ρ
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,hρ ρ h]
    ring
  rw [hg,intervalIntegral.integral_const_mul,←coreArea,
    core_area_exterior actualSmoothUnitCore (show actualSmoothUnitCore.b≤4 by norm_num [actualSmoothUnitCore]),
    mul_one]

theorem actual_total_curvature_of_the_four_resolved_chart_disks :
    (∑ _v : Bool×Bool, ∫ ρ in (0:ℝ)..4, ∫ _φ in (0:ℝ)..(2*Real.pi),
      radialGaussian (coreRadius actualSmoothUnitCore.w (1/2)) ρ*
        coreRadius actualSmoothUnitCore.w (1/2) ρ)=4*Real.pi := by
  simp only [actual_entire_resolved_cap_gauss_integral,Finset.sum_const,
    Finset.card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
  norm_num

#print axioms actual_four_core_screen_chart
#print axioms actual_four_core_screen_charts_disjoint
#print axioms actual_entire_resolved_cap_gauss_integral
#print axioms actual_total_curvature_of_the_four_resolved_chart_disks
end SAQG.Full.Gravity.ProductScreen
