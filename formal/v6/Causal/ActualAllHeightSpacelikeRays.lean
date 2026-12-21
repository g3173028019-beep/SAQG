import Causal.ActualAllHeightRayNorm

/-! Both actual exterior ray self-norms remain positive. The normal
rays are had from a true reordering of cap edges or a normalized
thin internal tetrahedron, not selected as extra angle data. -/
namespace SAQG.Causal.FacetTransport
open Matrix
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1100000

def heightLin3 (f : Fin 3→HeightVector) (c : Fin 3→ℝ) : HeightVector :=
  (c 0*(f 0).1+c 1*(f 1).1+c 2*(f 2).1,
   c 0*(f 0).2.1+c 1*(f 1).2.1+c 2*(f 2).2.1,
   c 0*(f 0).2.2.1+c 1*(f 1).2.2.1+c 2*(f 2).2.2.1,
   c 0*(f 0).2.2.2+c 1*(f 1).2.2.2+c 2*(f 2).2.2.2)

theorem actual_triple_gram_affine_rebase (f : Fin 3→HeightVector) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    heightTripleGram (fun j => heightLin3 f (C.col j)) = Cᵀ*heightTripleGram f*C := by
  ext i j
  simp only [heightTripleGram,Matrix.transpose_apply,Matrix.col_apply,Matrix.mul_apply,
    Fin.sum_univ_three,heightLin3,referenceMetric,obliqueEuclidean,referenceTiltForm]
  ring

theorem actual_triple_gram_affine_det (f : Fin 3→HeightVector) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    (heightTripleGram (fun j => heightLin3 f (C.col j))).det=C.det^2*(heightTripleGram f).det := by
  rw [actual_triple_gram_affine_rebase,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  ring

private theorem actual_internal_det_cast (e : ShellEdge) :
    (heightTripleGram (internalPlaneBasis (K:=ℝ) e)).det =
    ((leadingSpatialMinor (internalPlaneEntry (K:=ℚ) e) 2:ℚ):ℝ) := by
  rw [Matrix.det_fin_three]
  cases e <;> rename_i i <;> fin_cases i <;>
    norm_num [heightTripleGram,leadingSpatialMinor,internalPlaneEntry,internalPlaneBasis,
      ShellEdge.first,ShellEdge.second,equatorialVertex,obliqueReferencePoint,referenceMetric,referenceAlpha,
      obliqueEuclidean,referenceTiltForm]

private theorem actual_internal_reference_det_positive (e : ShellEdge) :
    0<(heightTripleGram (internalPlaneBasis (K:=ℝ) e)).det := by
  rw [actual_internal_det_cast]
  exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℚ)<1/100000) (exact_uniform_normalized_internal_minor e 2)

def actualThinFaceTransform (p w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-p,-p,w; 1,0,0; 0,1,0]

theorem actual_thin_face_det_positive (p w : ℝ) (e : ShellEdge) (hw : w≠0) :
    0<triangleGramDet (exteriorConePoint p e.first) (exteriorConePoint p e.second) ((w,0,0,0):HeightVector) := by
  let F := internalPlaneBasis (K:=ℝ) e
  let L := actualThinFaceTransform p w
  have G : (fun j => heightLin3 F (L.col j)) =
      ![exteriorConePoint p e.first,exteriorConePoint p e.second,(w,0,0,0)] := by
    funext j
    have Z (i : Link) : (obliqueReferencePoint ℝ (.shell i)).1=0 := by cases i <;> rfl
    fin_cases j <;> norm_num [heightLin3,F,L,actualThinFaceTransform,internalPlaneBasis,exteriorConePoint,Z]
  have D : L.det=w := by rw [Matrix.det_fin_three]; norm_num [L,actualThinFaceTransform]
  rw [← actual_height_triple_det,← G,actual_triple_gram_affine_det,D]
  exact mul_pos (sq_pos_of_ne_zero hw) (actual_internal_reference_det_positive e)

def actualSideFaceTransform : Matrix (Fin 3) (Fin 3) ℝ := !![1,0,0;0,1,0;-1,-1,-1]

private theorem side_edge_in_old_cap : ∀ (b : Bool) (m : Fin 3),
    (b,m)∈hingeCells (.old (.equatorial m)) := by decide +kernel

private theorem actual_side_old_face_det_positive (p z : ℝ) (b : Bool) (m : Fin 3)
    (A : 1≤p) (B : p≤3) :
    let h : RegisteredOpenHinge := .side b m
    0<triangleGramDet
      (actualExteriorVector p z h (.shell h.edge.first))
      (actualExteriorVector p z h (.shell h.edge.second))
      (actualExteriorVector p z h .old) := by
  let e : ShellEdge := .equatorial m
  let k : Link := if b then .U else .V
  let F : Fin 3→HeightVector := ![exteriorConePoint p e.first,exteriorConePoint p e.second,exteriorConePoint p k]
  let h : RegisteredOpenHinge := .side b m
  have N : 0<(heightTripleGram F).det := by
    dsimp only [F]
    rw [actual_height_triple_det]
    exact actual_cone_third_ray_det_positive p e (b,m) A B (side_edge_in_old_cap b m)
  have G : (fun j => heightLin3 F (actualSideFaceTransform.col j)) =
      ![actualExteriorVector p z h (.shell e.first),actualExteriorVector p z h (.shell e.second),
        actualExteriorVector p z h .old] := by
    funext j
    have Z (i : Link) : (obliqueReferencePoint ℝ (.shell i)).1=0 := by cases i <;> rfl
    fin_cases j <;> norm_num [heightLin3,F,e,k,h,actualSideFaceTransform,exteriorConePoint,actualExteriorVector,
      heightDifference,realHeightPoint,RegisteredOpenHinge.base,Z,sub_eq_add_neg]
  have D : actualSideFaceTransform.det= -1 := by rw [Matrix.det_fin_three]; norm_num [actualSideFaceTransform]
  change 0<triangleGramDet (actualExteriorVector p z h (.shell e.first))
    (actualExteriorVector p z h (.shell e.second)) (actualExteriorVector p z h .old)
  rw [← actual_height_triple_det,← G,actual_triple_gram_affine_det,D]
  simpa only [neg_sq,one_pow,one_mul] using N

private theorem actual_side_new_face_det_positive (z p : ℝ) (b : Bool) (m : Fin 3)
    (A : 1≤p) (B : p≤3) :
    let h : RegisteredOpenHinge := .side b m
    0<triangleGramDet
      (actualExteriorVector z p h (.shell h.edge.first))
      (actualExteriorVector z p h (.shell h.edge.second))
      (actualExteriorVector z p h .new) :=
  actual_side_old_face_det_positive p z b m A B

private theorem actual_old_cone_vector_rw (x y : ℝ) (e : ShellEdge) (i : Link) :
    actualExteriorVector x y (.old e) (.shell i)=exteriorConePoint x i :=
  by
    unfold actualExteriorVector
    rw [RegisteredOpenHinge.base,actual_height_diff_old_shell,actual_shell_apex_equals_exterior_cone_point]

private theorem actual_new_cone_vector_rw (x y : ℝ) (e : ShellEdge) (i : Link) :
    actualExteriorVector x y (.new e) (.shell i)=exteriorConePoint y i :=
  by
    unfold actualExteriorVector
    rw [RegisteredOpenHinge.base,actual_height_diff_new_shell,actual_shell_apex_equals_exterior_cone_point]

private theorem actual_old_cone_pole_ray_rw (x y : ℝ) (e : ShellEdge) :
    actualExteriorVector x y (.old e) .new=(y-x,0,0,0) := by
  simp [actualExteriorVector,RegisteredOpenHinge.base,heightDifference,realHeightPoint]

private theorem actual_new_cone_pole_ray_rw (x y : ℝ) (e : ShellEdge) :
    actualExteriorVector x y (.new e) .old=(x-y,0,0,0) := by
  simp [actualExteriorVector,RegisteredOpenHinge.base,heightDifference,realHeightPoint]

theorem actual_all_height_exterior_both_ray_norms_positive {x y : ℝ} (W : x<y)
    (X : 1≤x) (Y : y≤3) (h : RegisteredOpenHinge) (s : Bool×Fin 3) (H : s∈hingeCells h.hinge) :
    let d := heightRegistration x y
    0<registeredExteriorGram d h h.ray0 h.ray0∧0<registeredExteriorGram d h (h.ray1 s) (h.ray1 s) := by
  have X' := W.le.trans Y
  have Y' := X.trans W.le
  have T := actual_all_height_exterior_tangent_positive X X' Y' Y h
  refine ⟨actual_height_exterior_ray_positive_of_face x y h _ T ?_,
    actual_height_exterior_ray_positive_of_face x y h _ T ?_⟩
  · cases h with
    | old e =>
      simp only [RegisteredOpenHinge.ray0,RegisteredOpenHinge.edge,actual_old_cone_vector_rw,actual_old_cone_pole_ray_rw]
      exact actual_thin_face_det_positive x (y-x) e (sub_pos.2 W).ne'
    | new e =>
      simp only [RegisteredOpenHinge.ray0,RegisteredOpenHinge.edge,actual_new_cone_vector_rw,actual_new_cone_pole_ray_rw]
      exact actual_thin_face_det_positive y (x-y) e (sub_neg.2 W).ne
    | side b m => exact actual_side_old_face_det_positive x y b m X X'
  · cases h with
    | old e =>
      simp only [RegisteredOpenHinge.ray1,RegisteredOpenHinge.edge,actual_old_cone_vector_rw]
      exact actual_cone_third_ray_det_positive x e s X X' H
    | new e =>
      simp only [RegisteredOpenHinge.ray1,RegisteredOpenHinge.edge,actual_new_cone_vector_rw]
      have I := (new_hinge_incident_cell e s.1 s.2).1 H
      exact actual_cone_third_ray_det_positive y e s Y' Y ((old_hinge_incident_cell e s.1 s.2).2 I)
    | side b m => exact actual_side_new_face_det_positive x y b m Y' Y

theorem actual_all_height_exterior_branch {x y : ℝ} (X : 1≤x) (W : x<y) (Y : y≤3) :
    ExteriorBranchAt (heightRegistration x y) := by
  intro h
  refine ⟨actual_all_height_exterior_tangent_positive X (W.le.trans Y) (X.trans W.le) Y h,?_⟩
  intro s H
  obtain ⟨A,B⟩ := actual_all_height_exterior_both_ray_norms_positive W X Y h s H
  exact ⟨A,B,actual_height_exterior_normal_gap_positive W X Y h s H⟩

theorem actual_stationary_all_thin_positive_height_intervals {x y : ℝ} (X : 1≤x) (W : x<y) (Y : y≤3)
    (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    actualPoleMap c a (heightRegistration x y)=0 :=
  actual_all_height_pole_stationary W (actual_all_height_exterior_branch X W Y) c a

#print axioms actual_triple_gram_affine_rebase
#print axioms actual_all_height_exterior_both_ray_norms_positive
#print axioms actual_all_height_exterior_branch
#print axioms actual_stationary_all_thin_positive_height_intervals
end
end SAQG.Causal.FacetTransport
