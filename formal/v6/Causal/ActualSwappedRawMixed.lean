import Causal.ChronologicalPoleArithmetic

/-! Raw mixed second variation at the following genuine chronological
move. The common p=2 section retains V, so its entrance is V and its exit
is U. Orientation of the nonsymmetric metric is never swapped. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 2000000

abbrev secondOldControl : NorthLengthVariation := chronControl .second 1
abbrev secondNewControl : NorthLengthVariation := chronControl .second 2

private theorem cell_missing_north :
    ∀ s : Bool×Fin 3, s.1=false →
      (.shell .U : TentVertex)∉tentSimplex s.1 s.2 := by decide
private theorem cell_missing_south :
    ∀ s : Bool×Fin 3, s.1=true →
      (.shell .V : TentVertex)∉tentSimplex s.1 s.2 := by decide

private theorem new_old_V_rate_away (i j : TentVertex)
    (hi : i≠.shell .V) (hj : j≠.shell .V) : northLengthChange secondOldControl i j=0 := by
  cases i <;> cases j <;>
    first
    | rfl
    | (rename_i l; cases l <;> simp_all [northLengthChange,secondOldControl,chronControl,chronControlSlot,chronologicalOldPole,
        oldLengthSlot,newLengthSlot])

private theorem new_new_U_rate_away (i j : TentVertex)
    (hi : i≠.shell .U) (hj : j≠.shell .U) : northLengthChange secondNewControl i j=0 := by
  cases i <;> cases j <;>
    first
    | rfl
    | (rename_i l; cases l <;> simp_all [northLengthChange,secondNewControl,chronControl,chronControlSlot,chronologicalNewPole,
        oldLengthSlot,newLengthSlot])

private theorem hinge_mark_in_cell (s : Bool×Fin 3) (h : AllRegisteredHinge)
    (H : h∈registeredCellHinges s) (i : Fin 5) :
    registeredHingeFrame h s i∈tentSimplex s.1 s.2 := by
  rw [← (actual_registered_hinge_frame_labels s h H).2.1]
  exact Finset.mem_image.2 ⟨i,Finset.mem_univ _,rfl⟩

private theorem hinge_gram_shift_away (s : Bool×Fin 3) (h : AllRegisteredHinge)
    (H : h∈registeredCellHinges s) (v : NorthLengthVariation)
    (E : ∀ i j, i∈tentSimplex s.1 s.2 → j∈tentSimplex s.1 s.2 → northLengthChange v i j=0)
    (q : NorthLengthVariation) (t : ℝ) :
    registeredHingeGram (northLine q v t) h s=registeredHingeGram q h s := by
  unfold registeredHingeGram
  congr 1
  funext i j
  rw [reference_length_line_value,E _ _ (hinge_mark_in_cell s h H i) (hinge_mark_in_cell s h H j),mul_zero,add_zero]

private theorem reread_cell_term_shift_away (s : Bool×Fin 3) (h : AllRegisteredHinge)
    (H : h∈registeredCellHinges s) (v : NorthLengthVariation)
    (E : ∀ i j, i∈tentSimplex s.1 s.2 → j∈tentSimplex s.1 s.2 → northLengthChange v i j=0)
    (q : NorthLengthVariation) (t : ℝ) :
    rereadCellActionTerm (northLine q v t) s h=rereadCellActionTerm q s h := by
  unfold rereadCellActionTerm registeredLocalProjected registeredLocalTangentDet
  rw [hinge_gram_shift_away s h H v E q t]

private theorem anchor_frame_marks (h : RegisteredOpenHinge) :
    h.base∈h.hinge.vertices ∧ (.shell h.edge.first : TentVertex)∈h.hinge.vertices ∧
    (.shell h.edge.second : TentVertex)∈h.hinge.vertices := by revert h; decide
private theorem anchors_do_not_see_both_poles :
    ∀ h : RegisteredOpenHinge,
      ¬((.shell .U : TentVertex)∈h.hinge.vertices ∧ (.shell .V : TentVertex)∈h.hinge.vertices) := by decide

private theorem boundary_area_shift_away (h : RegisteredOpenHinge) (v : NorthLengthVariation)
    (E : ∀ i j, i∈h.hinge.vertices → j∈h.hinge.vertices → northLengthChange v i j=0)
    (q : NorthLengthVariation) (t : ℝ) :
    registeredExteriorArea (northLine q v t) h=registeredExteriorArea q h := by
  obtain ⟨p,g,w⟩ := anchor_frame_marks h
  unfold registeredExteriorArea
  rw [reference_length_line_value,reference_length_line_value,reference_length_line_value,
    E _ _ p g,E _ _ p w,E _ _ g w]
  simp only [mul_zero,add_zero]

private def swappedRectangular (f : NorthLengthVariation→ℝ) : Prop :=
  ∀ d x y, f (northLine (northLine d secondOldControl x) secondNewControl y)+f d =
    f (northLine d secondOldControl x)+f (northLine d secondNewControl y)

private theorem north_lines_commute (d u v : NorthLengthVariation) (x y : ℝ) :
    northLine (northLine d u x) v y=northLine (northLine d v y) u x := by
  simp only [northLine,add_right_comm]

private theorem rect_of_left_constant {f : NorthLengthVariation→ℝ}
    (H : ∀ d x, f (northLine d secondOldControl x)=f d) : swappedRectangular f := by
  intro d x y
  rw [north_lines_commute,H,H,add_comm]

private theorem rect_of_right_constant {f : NorthLengthVariation→ℝ}
    (H : ∀ d y, f (northLine d secondNewControl y)=f d) : swappedRectangular f := by
  intro d x y
  rw [H,H]

private theorem actual_cell_term_is_rectangular (s : Bool×Fin 3) (h : AllRegisteredHinge)
    (H : h∈registeredCellHinges s) : swappedRectangular (fun q => rereadCellActionTerm q s h) := by
  by_cases w : s.1=true
  · apply rect_of_left_constant
    exact reread_cell_term_shift_away s h H _ (fun i j hi hj =>
      new_old_V_rate_away i j (fun e => cell_missing_south s w (e ▸ hi))
        (fun e => cell_missing_south s w (e ▸ hj)))
  · have z : s.1=false := by cases E : s.1 <;> simp_all
    apply rect_of_right_constant
    exact reread_cell_term_shift_away s h H _ (fun i j hi hj =>
      new_new_U_rate_away i j (fun e => cell_missing_north s z (e ▸ hi))
        (fun e => cell_missing_north s z (e ▸ hj)))

private theorem actual_anchor_term_is_rectangular (h : RegisteredOpenHinge) (a : ℝ) :
    swappedRectangular (fun q => registeredExteriorArea q h*a) := by
  by_cases z : (.shell .U : TentVertex)∈h.hinge.vertices
  · have w : (.shell .V : TentVertex)∉h.hinge.vertices := fun e =>
      anchors_do_not_see_both_poles h ⟨z,e⟩
    apply rect_of_left_constant
    intro d t
    rw [boundary_area_shift_away h _ (fun i j hi hj =>
      new_old_V_rate_away i j (fun e => w (e ▸ hi)) (fun e => w (e ▸ hj)))]
  · apply rect_of_right_constant
    intro d t
    rw [boundary_area_shift_away h _ (fun i j hi hj =>
      new_new_U_rate_away i j (fun e => z (e ▸ hi)) (fun e => z (e ▸ hj)))]

private theorem actual_swapped_read_total_rectangular (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    swappedRectangular (cellReadTotal c a) := by
  intro d x y
  unfold cellReadTotal
  have Q := Finset.sum_congr rfl
    (fun s (_ : s∈(Finset.univ : Finset (Bool×Fin 3))) =>
      Finset.sum_congr rfl
        (fun h hh => actual_cell_term_is_rectangular s h hh d x y))
  have A := Finset.sum_congr rfl
    (fun h (_ : h∈(Finset.univ : Finset RegisteredOpenHinge)) =>
      actual_anchor_term_is_rectangular h (a h) d x y)
  simp only [Finset.sum_add_distrib] at Q A
  linear_combination c*Q+c*A

theorem exact_actual_swapped_raw_mixed_zero (q : NorthLengthVariation)
    (Cq : ClosedBranchAt q) (Bq : ExteriorBranchAt q) (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    lengthDirectional (fun d => lengthDirectional (actualRegisteredTotal c a) d secondOldControl) q secondNewControl=0 := by
  obtain ⟨S,ho,h0,hS⟩ := actual_branches_common_open_at q Cq Bq
  let F := actualRegisteredTotal c a
  let W := cellReadTotal c a
  have Eq (d : NorthLengthVariation) (hd : d∈S) :
      ∀ᶠ q in 𝓝 d, F q=W q := by
    have NN : ∀ᶠ q in 𝓝 d, q∈S := ho.mem_nhds hd
    exact NN.mono (fun q hq => actual_anchored_action_is_local_cell_reads q
      (hS q hq).1 (hS q hq).2 c a)
  have mx : ∀ᶠ y : ℝ in 𝓝 0, northLine q secondNewControl y∈S := by
    have hn : northLine q secondNewControl 0∈S := by simpa only [north_line_zero] using h0
    exact (north_line_smooth 1 q secondNewControl).continuous.continuousAt.eventually (ho.mem_nhds hn)
  have Z : ∀ᶠ y : ℝ in 𝓝 0,
      lengthDirectional F (northLine q secondNewControl y) secondOldControl=lengthDirectional F q secondOldControl := by
    filter_upwards [mx] with y hy
    let d := northLine q secondNewControl y
    have D := actual_length_directional_derivative F d secondOldControl
      ((actual_registered_total_smooth 1 d (hS d hy).1 (hS d hy).2 c a).differentiableAt (by norm_num))
    have O := actual_length_directional_derivative F q secondOldControl
      ((actual_registered_total_smooth 1 q (hS q h0).1 (hS q h0).2 c a).differentiableAt (by norm_num))
    have ed := ((north_line_smooth 1 d secondOldControl).continuous.continuousAt.tendsto).eventually
      (show ∀ᶠ q in 𝓝 (northLine d secondOldControl 0), F q=W q by simpa only [north_line_zero] using Eq d hy)
    have e0 := ((north_line_smooth 1 q secondOldControl).continuous.continuousAt.tendsto).eventually
      (show ∀ᶠ q in 𝓝 (northLine q secondOldControl 0), F q=W q by simpa only [north_line_zero] using Eq q h0)
    have J : (fun t => F (northLine q secondOldControl t)+(W d-W q)) =ᶠ[𝓝 0]
        (fun t => F (northLine d secondOldControl t)) := by
      filter_upwards [ed,e0] with t et e'
      change F (northLine q secondOldControl t)=W (northLine q secondOldControl t) at e'
      change F (northLine d secondOldControl t)=W (northLine d secondOldControl t) at et
      simp only [et,e']
      have J := actual_swapped_read_total_rectangular c a q t y
      change W (northLine (northLine q secondOldControl t) secondNewControl y)+W q =
        W (northLine q secondOldControl t)+W d at J
      rw [north_lines_commute] at J
      linarith
    exact D.unique ((O.add_const (W d-W q)).congr_of_eventuallyEq J.symm)
  have C : ContDiffAt ℝ 1 (fun d => lengthDirectional F d secondOldControl) q :=
    ((actual_registered_total_smooth 2 q (hS q h0).1 (hS q h0).2 c a).fderiv_right
      (by norm_num)).clm_apply contDiffAt_const
  have D := actual_length_directional_derivative (fun d => lengthDirectional F d secondOldControl) q secondNewControl
    (C.differentiableAt (by norm_num))
  exact D.unique ((hasDerivAt_const (0:ℝ) (lengthDirectional F q secondOldControl)).congr_of_eventuallyEq Z)

#print axioms exact_actual_swapped_raw_mixed_zero
end
end SAQG.Causal.FacetTransport
