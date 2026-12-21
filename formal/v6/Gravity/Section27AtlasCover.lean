import Gravity.Section27ResolvedSpecimen
import Gravity.Section27OpenSeam

/-! Every point of the actual specific spherical screen is in an
original flat sheet interior, a genuinely unfolded normal edge chart,
or one of the four prepared cap interiors. No arbitrary compact
manifold atlas existence is invoked. -/
noncomputable section
set_option autoImplicit false
open Set Topology
namespace SAQG.Full.Gravity.ProductScreen

def specimenRoof (p : FourCoreScreen) : RoofSphere :=
  actual_double_rectangle_roof_homeo (a:=8) (b:=8) (by norm_num) (by norm_num) p

private theorem side_sign_times_eq_abs (x : ℝ) :
    sheetSign (decide (0≤x))*x=abs x := by
  by_cases h : 0≤x
  · simp [sheetSign,h,abs_of_nonneg h]
  · simp [sheetSign,h,abs_of_neg (lt_of_not_ge h)]

private theorem concrete_cutoff_positive : 0<resolvedCutoffSquare := by
  unfold resolvedCutoffSquare
  apply sq_pos_of_pos
  rw [concreteWeldRadius_collar _ (by norm_num)]
  linarith only [concreteWeldIntercept_bounds.1]

theorem actual_specimen_vertices_lie_in_cap_interior (p : FourCoreScreen)
    (h : abs (specimenRoof p).val.1=1 ∧ abs (specimenRoof p).val.2.1=1) :
    ∃ s t : Bool, actual_corner_dist_sq 8 8 s t p<resolvedCutoffSquare := by
  revert h
  refine Quotient.inductionOn p ?_
  intro ⟨m,z⟩ h
  have h₁ : abs (z.1.val/8)=1 := h.1
  have h₂ : abs (z.2.val/8)=1 := h.2
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)] at h₁ h₂
  have hv₁ : abs z.1.val=8 := by linarith only [(div_eq_iff (by norm_num : (8:ℝ)≠0)).mp h₁]
  have hv₂ : abs z.2.val=8 := by linarith only [(div_eq_iff (by norm_num : (8:ℝ)≠0)).mp h₂]
  refine ⟨decide (0≤z.1.val),decide (0≤z.2.val),?_⟩
  change (8-sheetSign _*z.1.val)^2+(8-sheetSign _*z.2.val)^2<resolvedCutoffSquare
  rw [side_sign_times_eq_abs,side_sign_times_eq_abs,hv₁,hv₂]
  simpa using concrete_cutoff_positive

theorem actual_specific_spherical_atlas_covers (p : FourCoreScreen) :
    (∃ s t : Bool, actual_corner_dist_sq 8 8 s t p<resolvedCutoffSquare) ∨
    (specimenRoof p).val.2.2≠0 ∨
    (∃ s : Bool, abs (specimenRoof p).val.2.1<abs (specimenRoof p).val.1 ∧
      0<sheetSign s*(specimenRoof p).val.1) ∨
    (∃ t : Bool, abs (specimenRoof p).val.1<abs (specimenRoof p).val.2.1 ∧
      0<sheetSign t*(specimenRoof p).val.2.1) := by
  by_cases hz : (specimenRoof p).val.2.2=0
  · rcases actual_roof_seam_vertex_or_open_edge (specimenRoof p) hz with h|h|h
    · exact Or.inl (actual_specimen_vertices_lie_in_cap_interior p h)
    · refine Or.inr (Or.inr (Or.inl ⟨decide (0≤(specimenRoof p).val.1), h,?_⟩))
      rw [side_sign_times_eq_abs]
      exact lt_of_le_of_lt (abs_nonneg _) h
    · refine Or.inr (Or.inr (Or.inr ⟨decide (0≤(specimenRoof p).val.2.1),h,?_⟩))
      rw [side_sign_times_eq_abs]
      exact lt_of_le_of_lt (abs_nonneg _) h
  · exact Or.inr (Or.inl hz)

#print axioms actual_specimen_vertices_lie_in_cap_interior
#print axioms actual_specific_spherical_atlas_covers
end SAQG.Full.Gravity.ProductScreen
