import Gravity.Section27ActualScalarCore
import Gravity.Section27QuietEdgeLocalWitness
import Gravity.Section27WeldFlatArea

/-! The actual four-core quotient is covered by strict cap and flat
interiors, eligible straight seams, and exact circular weld cutoffs.
The native-coordinate realization uses the existing scalar atlas maps. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Topology
namespace SAQG.Full.Gravity.ProductScreen
open LocalPoincare EdgeChart

theorem actual_quiet_flat_region_right_inverse (s : Bool) (p : FourCoreScreen)
    (hp : p∈actualFlatRegion s strictFlatBox) :
    concreteFlatSheet s (actualFlatCoords p)=p := by
  revert hp
  refine Quotient.inductionOn p ?_
  rintro ⟨t,q⟩ hp
  have hs : 0<sheetSign s*(sheetSign t*(1-rectRadius 8 8 q)) := hp.1
  have h0 : 0≤1-rectRadius 8 8 q :=
    sub_nonneg.mpr (rect_radius_le_one (by norm_num) (by norm_num) q)
  have he : s=t := by
    cases s <;> cases t <;> simp_all [sheetSign] <;> linarith
  subst t
  rw [←native_flat_sheet_own_registered_rep s q,
    actual_flat_coords_roundtrip s _ ⟨q.1.property,q.2.property⟩]

theorem actual_nonzero_roof_depth_in_strict_flat_interior (p : FourCoreScreen)
    (hZ : roofSignedDepth p≠0) (hE : p∈quietExterior) :
    ∃ s, p∈actualFlatRegion s strictFlatBox := by
  revert hZ hE
  refine Quotient.inductionOn p ?_
  rintro ⟨s,q⟩ hZ hE
  have hr : rectRadius 8 8 q≤1 := rect_radius_le_one (by norm_num) (by norm_num) q
  have hn : rectRadius 8 8 q<1 := by
    refine lt_of_le_of_ne hr ?_
    intro he
    apply hZ
    change sheetSign s*(1-rectRadius 8 8 q)=0
    rw [he,sub_self,mul_zero]
  have hx : |q.1.val/8|<1 := (le_max_left _ _ : |q.1.val/8|≤rectRadius 8 8 q).trans_lt hn
  have hy : |q.2.val/8|<1 := (le_max_right _ _ : |q.2.val/8|≤rectRadius 8 8 q).trans_lt hn
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)] at hx hy
  have hx' : |q.1.val|<8 := by linarith only [hx]
  have hy' : |q.2.val|<8 := by linarith only [hy]
  refine ⟨s,⟨?_,?_,hE⟩⟩
  · change 0<sheetSign s*(sheetSign s*(1-rectRadius 8 8 q))
    cases s <;> simp [sheetSign,sub_pos.mpr hn]
  · change actualFlatCoords (Quotient.mk (rectangleSeam 8 8) (s,q))∈strictFlatBox
    rw [←native_flat_sheet_own_registered_rep s q,
      actual_flat_coords_roundtrip s _ ⟨q.1.property,q.2.property⟩]
    exact ⟨abs_lt.mp hx',abs_lt.mp hy'⟩

theorem actual_strict_cap_native_chart_coordinate (v : Bool×Bool) (p : FourCoreScreen)
    (hp : actual_corner_dist_sq 8 8 v.1 v.2 p<resolvedCutoffSquare) :
    ∃ z : ℝ×ℝ, cornerRad z<4 ∧ capCartesianToScreen v z=p := by
  let P : ResolvedCornerPatch v.1 v.2 := ⟨p,hp.le⟩
  let e := actual_four_core_screen_chart v.1 v.2
  let z := e P
  have hDist := actual_cap_chart_old_distance v z
  change actual_corner_dist_sq 8 8 v.1 v.2 (e.symm (e P)).val =
    (concreteWeldRadius (cornerRad z.val))^2 at hDist
  rw [Homeomorph.symm_apply_apply] at hDist
  have hS : (concreteWeldRadius (cornerRad z.val))^2 < (concreteWeldRadius 4)^2 := by
    rw [←hDist]
    exact hp
  have hnon (r : ℝ) (hr : 0≤r) : 0≤concreteWeldRadius r := by
    have h := concreteWeldRadius_increasing.monotone hr
    rwa [concreteWeldRadius_interior 0 (by norm_num)] at h
  have hz : cornerRad z.val<4 :=
    concreteWeldRadius_increasing.lt_iff_lt.mp
      ((sq_lt_sq₀ (hnon _ (Real.sqrt_nonneg _)) (hnon 4 (by norm_num))).mp hS)
  refine ⟨z.val,hz,?_⟩
  have hCl : clampCap z.val=z := Subtype.ext (actual_clamp_cap_is_exact _ z.property)
  change (e.symm (clampCap z.val)).val=p
  rw [hCl]
  exact congrArg Subtype.val (e.symm_apply_apply P)

/-- Four genuinely eligible geometric alternatives, chosen from strict
radius comparison and exact equality, before any analytic selector.
The straight-edge alternative is for an actual old seam point; all
four old vertices have already been absorbed by cap interiors. -/
theorem original_actual_four_core_point_geometric_classification (p : FourCoreScreen) :
    (∃ v : Bool×Bool, actual_corner_dist_sq 8 8 v.1 v.2 p<resolvedCutoffSquare) ∨
    (∃ s : Bool, p∈actualFlatRegion s strictFlatBox) ∨
    (∃ axis side : Bool, roofSignedDepth p=0 ∧ p∈edgeWedge axis side ∧ p∈quietExterior) ∨
    (∃ v : Bool×Bool, actual_corner_dist_sq 8 8 v.1 v.2 p=resolvedCutoffSquare ∧
      p∈ActualWeldOpen v) := by
  by_cases hCap : ∃ v : Bool×Bool, actual_corner_dist_sq 8 8 v.1 v.2 p<resolvedCutoffSquare
  · exact Or.inl hCap
  by_cases hWeld : ∃ v : Bool×Bool, actual_corner_dist_sq 8 8 v.1 v.2 p=resolvedCutoffSquare
  · obtain ⟨v,hv⟩ := hWeld
    exact Or.inr (Or.inr (Or.inr ⟨v,hv,actual_cutoff_point_in_weld_open v p hv⟩))
  have hE : p∈quietExterior := by
    apply mem_iInter.mpr
    intro v
    exact lt_of_le_of_ne (le_of_not_gt (fun h=>hCap ⟨v,h⟩)) (fun h=>hWeld ⟨v,h.symm⟩)
  by_cases hZ : roofSignedDepth p=0
  · rcases actual_specific_spherical_atlas_covers p with hc|hd|hx|hy
    · obtain ⟨s,t,hst⟩ := hc
      exact False.elim (hCap ⟨(s,t),hst⟩)
    · exact False.elim (hd hZ)
    · obtain ⟨side,h1,h2⟩ := hx
      exact Or.inr (Or.inr (Or.inl ⟨true,side,hZ,⟨h1,h2⟩,hE⟩))
    · obtain ⟨side,h1,h2⟩ := hy
      exact Or.inr (Or.inr (Or.inl ⟨false,side,hZ,⟨h1,h2⟩,hE⟩))
  · exact Or.inr (Or.inl (actual_nonzero_roof_depth_in_strict_flat_interior p hZ hE))

/-- Typed version on the pre-existing actual scalar chart index and
its actual maps. It supplies valid native parameters but does not
select any rectangle, analytic witness, or compact subcover. -/
theorem original_actual_scalar_chart_parameters_cover (p : FourCoreScreen) :
    ∃ j : ActualScalarChart, ∃ z : ℝ×ℝ,
      z∈actualScalarChartDomain j ∧ actualScalarChartToScreen j z=p := by
  rcases original_actual_four_core_point_geometric_classification p with hc|hf|he|hw
  · obtain ⟨v,hv⟩ := hc
    obtain ⟨z,hz,hp⟩ := actual_strict_cap_native_chart_coordinate v p hv
    exact ⟨.cap v,z,hz,hp⟩
  · obtain ⟨s,hs⟩ := hf
    have hP := actual_quiet_flat_region_right_inverse s p hs
    refine ⟨.flat s,actualFlatCoords p,⟨hs.2.1,?_⟩,hP⟩
    change concreteFlatSheet s (actualFlatCoords p)∈quietExterior
    rw [hP]
    exact hs.2.2
  · obtain ⟨axis,side,_,hW,hE⟩ := he
    exact ⟨.edge axis side,edgeCoords axis p,
      actual_edge_coordinates_safe_of_exterior axis side p hW hE,
      (actual_edge_wedge_point_right_inverse axis side p hW).2⟩
  · obtain ⟨v,_,hW⟩ := hw
    let P : ActualWeldOpen v := ⟨p,hW⟩
    let Z := actual_weld_annulus_chart v P
    refine ⟨.weld v,Z.val,Z.property,?_⟩
    rw [actual_scalar_weld_native_inverse v Z]
    exact congrArg Subtype.val ((actual_weld_annulus_chart v).symm_apply_apply P)

#print axioms actual_quiet_flat_region_right_inverse
#print axioms actual_nonzero_roof_depth_in_strict_flat_interior
#print axioms actual_strict_cap_native_chart_coordinate
#print axioms original_actual_four_core_point_geometric_classification
#print axioms original_actual_scalar_chart_parameters_cover
end SAQG.Full.Gravity.ProductScreen
