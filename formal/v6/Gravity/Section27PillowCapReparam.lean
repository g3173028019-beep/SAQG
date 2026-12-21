import Gravity.Section27PillowRadialLift

/-! Actual cap-coordinate reattachment to the pillowcase. The inverse
of the smooth isothermal chart is a genuine global map, uniquely
proved from the strict radial bijection. The old topological weld is
used only after reparametrization, and only matches the identity on
the verified collar. -/
namespace SAQG.Full.Gravity.ProductScreen
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 900000

private theorem iso_zero : isothermalRadius 0=0 :=
  isothermalRadius_at_centre 0 (by norm_num)

theorem actual_cap_isothermal_chart_bijective : Bijective isothermalCapChart := by
  constructor
  · intro z w H
    have R : cornerRad z=cornerRad w := actual_cap_isothermal_radius_increasing.injective (by
      simpa only [actual_cap_isothermal_chart_radius] using congrArg cornerRad H)
    unfold isothermalCapChart at H
    rw [←R] at H
    have A := (isoRadialFactor_positive (cornerRad z)).ne'
    exact Prod.ext (mul_left_cancel₀ A (congrArg Prod.fst H))
      (mul_left_cancel₀ A (congrArg Prod.snd H))
  · intro y
    obtain ⟨r,Q⟩ := actual_isothermal_radius_surjective (cornerRad y)
    have A := (isoRadialFactor_positive r).ne'
    let x := cornerScale (isoRadialFactor r)⁻¹ y
    have X : cornerRad x=r := by
      unfold x
      rw [corner_scale_rad _ (inv_nonneg.mpr (isoRadialFactor_positive r).le),←Q,isothermalRadius]
      field_simp [A]
    refine ⟨x,?_⟩
    rw [isothermalCapChart,X]
    apply Prod.ext <;> simp [x,cornerScale,mul_inv_cancel_left₀ A]

def actualCapIsothermalEquiv : (ℝ×ℝ) ≃ (ℝ×ℝ) :=
  Equiv.ofBijective isothermalCapChart actual_cap_isothermal_chart_bijective

theorem actual_cap_iso_inverse_smooth :
    ContDiff ℝ ∞ (actualCapIsothermalEquiv.symm : ℝ×ℝ→ℝ×ℝ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  let z := actualCapIsothermalEquiv.symm y
  have E : isothermalCapChart z=y := actualCapIsothermalEquiv.apply_symm_apply y
  obtain ⟨g,S,R,H⟩ := actual_cap_isothermal_has_smooth_local_inverse z
  rw [E] at H
  have T : y∈g.target := by
    rw [←E,←R]
    exact g.map_source S
  apply H.congr_of_eventuallyEq
  filter_upwards [g.open_target.mem_nhds T] with w W
  apply actual_cap_isothermal_chart_bijective.injective
  rw [←R]
  calc
    g (actualCapIsothermalEquiv.symm w)=w := by
      rw [R]
      exact actualCapIsothermalEquiv.apply_symm_apply w
    _=g (g.symm w) := (g.right_inv W).symm

/-- Cap transition that retains the exact original angle and
uses (R(ρ_{new})=c σ(ρ_{old})^2) rather than (ρ_{new}=ρ_{old}). -/
def actualPillowCapReparam (z : ℝ×ℝ) : ℝ×ℝ :=
  actualCapIsothermalEquiv.symm (cornerScale isoWeldScale (actual_cap_disk_weld z))

theorem actual_pillow_cap_reparam_chart_eq (z : ℝ×ℝ) :
    isothermalCapChart (actualPillowCapReparam z)=
      cornerScale isoWeldScale (actual_cap_disk_weld z) :=
  actualCapIsothermalEquiv.apply_symm_apply _

theorem actual_pillow_cap_reparam_radius (z : ℝ×ℝ) :
    cornerRad (actualPillowCapReparam z)=
      actualPillowRadius ((concreteWeldRadius (cornerRad z))^2) := by
  apply actual_cap_isothermal_radius_increasing.injective
  rw [←actual_cap_isothermal_chart_radius,actual_pillow_cap_reparam_chart_eq,corner_scale_rad _
    isoWeldScale_pos.le,actual_cap_disk_weld_radius,actual_pillow_radius_readback]

theorem actual_pillow_cap_reparam_identity_on_collar (z : ℝ×ℝ) (H : 3≤cornerRad z) :
    actualPillowCapReparam z=z := by
  apply actual_cap_isothermal_chart_bijective.injective
  rw [actual_pillow_cap_reparam_chart_eq,actual_cap_isothermal_chart_weld z H]

theorem actual_pillow_cap_reparam_continuous : Continuous actualPillowCapReparam := by
  have C : Continuous (cornerScale isoWeldScale) := by unfold cornerScale; fun_prop
  exact actual_cap_iso_inverse_smooth.continuous.comp (C.comp actual_cap_disk_weld_continuous)

theorem actual_pillow_cap_reparam_uses_square (q : ℝ×ℝ) (z : ℂ)
    (E : actual_cap_disk_weld q=unfoldedCornerSquare (branchPair z)) :
    isothermalCapChart (actualPillowCapReparam q)=
      cornerScale isoWeldScale (branchPair (pillowSquare z)) := by
  rw [actual_pillow_cap_reparam_chart_eq,E,actual_complex_square_is_old_corner_square]

#print axioms actual_cap_isothermal_chart_bijective
#print axioms actual_cap_iso_inverse_smooth
#print axioms actual_pillow_cap_reparam_chart_eq
#print axioms actual_pillow_cap_reparam_radius
#print axioms actual_pillow_cap_reparam_identity_on_collar
#print axioms actual_pillow_cap_reparam_continuous
#print axioms actual_pillow_cap_reparam_uses_square
end
end SAQG.Full.Gravity.ProductScreen

