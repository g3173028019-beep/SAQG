import Causal.ActualRegisteredSchlafli

/-! The unreduced mixed entrance/exit row in wedge:mixed is zero because
its two control edges never occur in one actual cell. This is an identity
of the manuscript's complete anchored action on its open length branch. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 2000000

abbrev oldUControl : NorthLengthVariation := referenceControl 1
abbrev newVControl : NorthLengthVariation := referenceControl 2

def actualRegisteredTotal (c : ℝ) (a : RegisteredOpenHinge→ℝ) (d : NorthLengthVariation) : ℝ :=
  closedAction c d+registeredExteriorAction c a d

theorem actual_registered_total_smooth (n : WithTop ℕ∞) (d : NorthLengthVariation)
    (C : ClosedBranchAt d) (B : ExteriorBranchAt d) (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    ContDiffAt ℝ n (actualRegisteredTotal c a) d :=
  (actual_closed_action_smooth n d C c).add (actual_exterior_action_smooth n d B c a)

theorem actual_cells_do_not_share_both_poles :
    ∀ s : Bool×Fin 3, ¬((.shell .U : TentVertex)∈tentSimplex s.1 s.2 ∧
      (.shell .V : TentVertex)∈tentSimplex s.1 s.2) := by decide

private theorem cell_missing_north :
    ∀ s : Bool×Fin 3, s.1=false →
      (.shell .U : TentVertex)∉tentSimplex s.1 s.2 := by decide
private theorem cell_missing_south :
    ∀ s : Bool×Fin 3, s.1=true →
      (.shell .V : TentVertex)∉tentSimplex s.1 s.2 := by decide

private theorem old_U_rate_away (i j : TentVertex)
    (hi : i≠.shell .U) (hj : j≠.shell .U) : northLengthChange oldUControl i j=0 := by
  cases i <;> cases j <;>
    first
    | rfl
    | (rename_i l; cases l <;> simp_all [northLengthChange,oldUControl,referenceControl,referenceControlSlot,
        oldLengthSlot,newLengthSlot])

private theorem new_V_rate_away (i j : TentVertex)
    (hi : i≠.shell .V) (hj : j≠.shell .V) : northLengthChange newVControl i j=0 := by
  cases i <;> cases j <;>
    first
    | rfl
    | (rename_i l; cases l <;> simp_all [northLengthChange,newVControl,referenceControl,referenceControlSlot,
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

def rereadCellActionTerm (q : NorthLengthVariation) (s : Bool×Fin 3) (h : AllRegisteredHinge) : ℝ :=
  (√(registeredLocalTangentDet q h s)/2)*
    canonicalGramTurn (registeredLocalProjected q h s 0 0) (registeredLocalProjected q h s 1 1)
      (registeredLocalProjected q h s 0 1)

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

def cellReadTotal (c : ℝ) (a : RegisteredOpenHinge→ℝ) (d : NorthLengthVariation) : ℝ :=
  c*(∑ s : Bool×Fin 3, ∑ h∈registeredCellHinges s, rereadCellActionTerm d s h)+
    c*(∑ h : RegisteredOpenHinge, registeredExteriorArea d h*a h)

theorem actual_anchored_action_is_local_cell_reads (q : NorthLengthVariation)
    (C : ClosedBranchAt q) (B : ExteriorBranchAt q) (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    actualRegisteredTotal c a q=cellReadTotal c a q := by
  have W (s : Bool×Fin 3) (h : AllRegisteredHinge) :
      rereadCellActionTerm q s h=allRegisteredArea q h*allRegisteredAngle q h s := by
    unfold rereadCellActionTerm
    rw [registered_local_hinge_area_is_geometric q h s (registered_local_tangent_strict q h s C B).le,
      registered_local_angle_is_actual q C h s]
  unfold actualRegisteredTotal closedAction registeredExteriorAction registeredExteriorTurn cellReadTotal
  simp_rw [closed_angle_is_incident_cell_sum q, W, mul_add, Finset.sum_add_distrib]
  have E : (∑ i : ClosedHingeIndex, closedArea q i*
        ∑ s∈hingeCells (.pole (closedLink i)), closedCellAngle q i s) +
      (∑ h : RegisteredOpenHinge, registeredExteriorArea q h*
        ∑ s∈hingeCells h.hinge, registeredExteriorLocalTurn q h s) =
      ∑ h : AllRegisteredHinge, allRegisteredArea q h*
        ∑ s∈hingeCells (allRegisteredHinge h), allRegisteredAngle q h s := by
    exact (Fintype.sum_sum_type (fun h : AllRegisteredHinge => allRegisteredArea q h*
      ∑ s∈hingeCells (allRegisteredHinge h), allRegisteredAngle q h s)).symm
  have Q : (∑ s : Bool×Fin 3, ∑ h∈registeredCellHinges s,
      allRegisteredArea q h*allRegisteredAngle q h s) =
      ∑ h : AllRegisteredHinge, allRegisteredArea q h*
        ∑ s∈hingeCells (allRegisteredHinge h), allRegisteredAngle q h s := by
    unfold registeredCellHinges
    simp only [Finset.sum_filter,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_mem,Finset.univ_inter]
  rw [Q,← E]
  ring

def UVRectangular (f : NorthLengthVariation→ℝ) : Prop :=
  ∀ d x y, f (northLine (northLine d oldUControl x) newVControl y)+f d =
    f (northLine d oldUControl x)+f (northLine d newVControl y)

private theorem north_lines_commute (d u v : NorthLengthVariation) (x y : ℝ) :
    northLine (northLine d u x) v y=northLine (northLine d v y) u x := by
  simp only [northLine,add_right_comm]

private theorem rect_of_left_constant {f : NorthLengthVariation→ℝ}
    (H : ∀ d x, f (northLine d oldUControl x)=f d) : UVRectangular f := by
  intro d x y
  rw [north_lines_commute,H,H,add_comm]

private theorem rect_of_right_constant {f : NorthLengthVariation→ℝ}
    (H : ∀ d y, f (northLine d newVControl y)=f d) : UVRectangular f := by
  intro d x y
  rw [H,H]

private theorem actual_cell_term_is_rectangular (s : Bool×Fin 3) (h : AllRegisteredHinge)
    (H : h∈registeredCellHinges s) : UVRectangular (fun q => rereadCellActionTerm q s h) := by
  by_cases w : s.1=true
  · apply rect_of_right_constant
    exact reread_cell_term_shift_away s h H _ (fun i j hi hj =>
      new_V_rate_away i j (fun e => cell_missing_south s w (e ▸ hi))
        (fun e => cell_missing_south s w (e ▸ hj)))
  · have z : s.1=false := by cases E : s.1 <;> simp_all
    apply rect_of_left_constant
    exact reread_cell_term_shift_away s h H _ (fun i j hi hj =>
      old_U_rate_away i j (fun e => cell_missing_north s z (e ▸ hi))
        (fun e => cell_missing_north s z (e ▸ hj)))

private theorem actual_anchor_term_is_rectangular (h : RegisteredOpenHinge) (a : ℝ) :
    UVRectangular (fun q => registeredExteriorArea q h*a) := by
  by_cases z : (.shell .U : TentVertex)∈h.hinge.vertices
  · have w : (.shell .V : TentVertex)∉h.hinge.vertices := fun e =>
      anchors_do_not_see_both_poles h ⟨z,e⟩
    apply rect_of_right_constant
    intro d t
    rw [boundary_area_shift_away h _ (fun i j hi hj =>
      new_V_rate_away i j (fun e => w (e ▸ hi)) (fun e => w (e ▸ hj)))]
  · apply rect_of_left_constant
    intro d t
    rw [boundary_area_shift_away h _ (fun i j hi hj =>
      old_U_rate_away i j (fun e => z (e ▸ hi)) (fun e => z (e ▸ hj)))]

theorem actual_cell_read_total_rectangular (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    UVRectangular (cellReadTotal c a) := by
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

theorem exact_actual_reference_raw_mixed_zero (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    lengthDirectional (fun d => lengthDirectional (actualRegisteredTotal c a) d oldUControl) 0 newVControl=0 := by
  obtain ⟨S,ho,h0,hS⟩ := actual_open_and_interior_common_neighborhood
  let F := actualRegisteredTotal c a
  let W := cellReadTotal c a
  have Eq (d : NorthLengthVariation) (hd : d∈S) :
      ∀ᶠ q in 𝓝 d, F q=W q := by
    have NN : ∀ᶠ q in 𝓝 d, q∈S := ho.mem_nhds hd
    exact NN.mono (fun q hq => actual_anchored_action_is_local_cell_reads q
      (hS q hq).1 (hS q hq).2 c a)
  have mx : ∀ᶠ y : ℝ in 𝓝 0, northLine 0 newVControl y∈S := by
    have hn : northLine 0 newVControl 0∈S := by simpa only [north_line_zero] using h0
    exact (north_line_smooth 1 0 newVControl).continuous.continuousAt.eventually (ho.mem_nhds hn)
  have Z : ∀ᶠ y : ℝ in 𝓝 0,
      lengthDirectional F (northLine 0 newVControl y) oldUControl=lengthDirectional F 0 oldUControl := by
    filter_upwards [mx] with y hy
    let d := northLine 0 newVControl y
    have D := actual_length_directional_derivative F d oldUControl
      ((actual_registered_total_smooth 1 d (hS d hy).1 (hS d hy).2 c a).differentiableAt (by norm_num))
    have O := actual_length_directional_derivative F 0 oldUControl
      ((actual_registered_total_smooth 1 0 (hS 0 h0).1 (hS 0 h0).2 c a).differentiableAt (by norm_num))
    have ed := ((north_line_smooth 1 d oldUControl).continuous.continuousAt.tendsto).eventually
      (show ∀ᶠ q in 𝓝 (northLine d oldUControl 0), F q=W q by simpa only [north_line_zero] using Eq d hy)
    have e0 := ((north_line_smooth 1 0 oldUControl).continuous.continuousAt.tendsto).eventually
      (show ∀ᶠ q in 𝓝 (northLine 0 oldUControl 0), F q=W q by simpa only [north_line_zero] using Eq 0 h0)
    have J : (fun t => F (northLine 0 oldUControl t)+(W d-W 0)) =ᶠ[𝓝 0]
        (fun t => F (northLine d oldUControl t)) := by
      filter_upwards [ed,e0] with t et e'
      change F (northLine 0 oldUControl t)=W (northLine 0 oldUControl t) at e'
      change F (northLine d oldUControl t)=W (northLine d oldUControl t) at et
      simp only [et,e']
      have J := actual_cell_read_total_rectangular c a 0 t y
      change W (northLine (northLine 0 oldUControl t) newVControl y)+W 0 =
        W (northLine 0 oldUControl t)+W d at J
      rw [north_lines_commute] at J
      linarith
    exact D.unique ((O.add_const (W d-W 0)).congr_of_eventuallyEq J.symm)
  have C : ContDiffAt ℝ 1 (fun d => lengthDirectional F d oldUControl) 0 :=
    ((actual_registered_total_smooth 2 0 (hS 0 h0).1 (hS 0 h0).2 c a).fderiv_right
      (by norm_num)).clm_apply contDiffAt_const
  have D := actual_length_directional_derivative (fun d => lengthDirectional F d oldUControl) 0 newVControl
    (C.differentiableAt (by norm_num))
  exact D.unique ((hasDerivAt_const (0:ℝ) (lengthDirectional F 0 oldUControl)).congr_of_eventuallyEq Z)

#print axioms actual_cells_do_not_share_both_poles
#print axioms actual_anchored_action_is_local_cell_reads
#print axioms exact_actual_reference_raw_mixed_zero
end
end SAQG.Causal.FacetTransport
