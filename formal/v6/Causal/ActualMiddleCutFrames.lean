import Causal.ActualFlatCutWardTangent
import Mathlib.Topology.Instances.Matrix

/-! The common registered cut has five variable legs and nine coned
triangles. Each such triangle lies on two cells on each side. These
signed ambient determinants use the SAME actual three-tip flat path
and the marked shell, not independent coordinates per boundary. -/
namespace SAQG.Causal.FacetTransport
open Filter Matrix
open scoped Topology Matrix BigOperators
noncomputable section
set_option maxHeartbeats 190000

def middleLeftFace : ShellEdge → Bool×Fin 3
  | .equatorial m => (true,m)
  | .north i => (true,i+1)
  | .south i => (false,i+1)

def middleRightFace : ShellEdge → Bool×Fin 3
  | .equatorial m => (false,m)
  | .north i => (true,i+2)
  | .south i => (false,i+2)

def middleFaceThird (e : ShellEdge) (s : Bool×Fin 3) : Link := e.third s.1 s.2

theorem actual_middle_cut_nine_coned_hinges : Fintype.card ShellEdge=9 := by decide

theorem middle_actual_incident_faces (e : ShellEdge) :
    hingeCells (.new e)={middleLeftFace e,middleRightFace e} ∧
    hingeCells (.old e)={middleLeftFace e,middleRightFace e} ∧
    middleLeftFace e≠middleRightFace e := by
  cases e <;> rename_i i <;> revert i <;> decide

def middleAmbientCoord (w : FlatWardVector) : Fin 4→ℝ := ![w.1,w.2.1,w.2.2.1,w.2.2.2]

def middleAmbientFrame (a b r s : FlatWardVector) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (![middleAmbientCoord a,middleAmbientCoord b,middleAmbientCoord r,middleAmbientCoord s] j) i

def middleShellOrientedVolume (i j k : Link) : ℝ :=
  let u := actualShellVector i
  let v := actualShellVector j
  let w := actualShellVector k
  (!![u.2.1,v.2.1,w.2.1;u.2.2.1,v.2.2.1,w.2.2.1;u.2.2.2,v.2.2.2,w.2.2.2] :
    Matrix (Fin 3) (Fin 3) ℝ).det

theorem middle_actual_shell_opposite_faces (e : ShellEdge) :
    let s := middleShellOrientedVolume e.first e.second (middleFaceThird e (middleLeftFace e))
    let t := middleShellOrientedVolume e.first e.second (middleFaceThird e (middleRightFace e))
    s^2=1 ∧ t=-s := by
  cases e <;> rename_i i <;> fin_cases i <;>
    norm_num [middleShellOrientedVolume,middleLeftFace,middleRightFace,middleFaceThird,
      ShellEdge.first,ShellEdge.second,ShellEdge.third,equatorialVertex,remainingEquator,
      actualShellVector,obliqueReferencePoint,Matrix.det_fin_three]

private theorem middle_laplace_reference (x b : ℝ) (u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃ : ℝ) :
    (middleAmbientFrame (-b,u₁,u₂,u₃) (-b,v₁,v₂,v₃) (x-b,0,0,0) (-b,w₁,w₂,w₃)).det =
      (x-b)*(!![u₁,v₁,w₁;u₂,v₂,w₂;u₃,v₃,w₃] : Matrix (Fin 3) (Fin 3) ℝ).det := by
  let M := middleAmbientFrame (-b,u₁,u₂,u₃) (-b,v₁,v₂,v₃) (x-b,0,0,0) (-b,w₁,w₂,w₃)
  have H : M.submatrix (0:Fin 4).succAbove (2:Fin 4).succAbove =
      (!![u₁,v₁,w₁;u₂,v₂,w₂;u₃,v₃,w₃] : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have m0 : M 0 2=x-b := rfl
  have m1 : M 1 2=0 := rfl
  have m2 : M 2 2=0 := rfl
  have m3 : M 3 2=0 := rfl
  change M.det=_
  rw [Matrix.det_succ_column M 2,Fin.sum_univ_four,m0,m1,m2,m3,H]
  norm_num

def actualMiddleCutFrame (m p Q : ℝ) (u v : TipDirections) (e : ShellEdge) (s : Bool×Fin 3)
    (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let b := flatWardTip m u t
  middleAmbientFrame (flatWardShell Q t e.first-b) (flatWardShell Q t e.second-b)
    (flatWardTip p v t-b) (flatWardShell Q t (middleFaceThird e s)-b)

theorem flat_ward_tip_at_zero (p : ℝ) (u : TipDirections) : flatWardTip p u 0=(p,0,0,0) := by
  simp [flatWardTip,heightTangent,Prod.smul_mk,smul_eq_mul]

theorem flat_ward_shell_at_zero (Q : ℝ) (i : Link) : flatWardShell Q 0 i=actualShellVector i := by
  simp [flatWardShell]

theorem actual_middle_cut_frame_det_reference (m p Q : ℝ) (u v : TipDirections)
    (e : ShellEdge) (s : Bool×Fin 3) :
    (actualMiddleCutFrame m p Q u v e s 0).det =
      (p-m)*middleShellOrientedVolume e.first e.second (middleFaceThird e s) := by
  have A (k : Link) : (actualShellVector k).1=0 := by cases k <;> rfl
  unfold actualMiddleCutFrame middleShellOrientedVolume
  simp only [flat_ward_tip_at_zero,flat_ward_shell_at_zero]
  have E (w : FlatWardVector) (h : w.1=0) :
      w-(m,0,0,0)=(-m,w.2.1,w.2.2.1,w.2.2.2) := by
    ext <;> simp [h]
  have F : ((p,0,0,0):FlatWardVector)-(m,0,0,0)=(p-m,0,0,0) := by
    ext <;> simp
  have H₁ := E (actualShellVector e.first) (A e.first)
  have H₂ := E (actualShellVector e.second) (A e.second)
  have H₃ := E (actualShellVector (middleFaceThird e s)) (A (middleFaceThird e s))
  rw [H₁,H₂,H₃,F]
  exact middle_laplace_reference p m _ _ _ _ _ _ _ _ _

private theorem flat_ward_tip_continuous (p : ℝ) (u : TipDirections) :
    Continuous (flatWardTip p u) := by unfold flatWardTip; fun_prop

private theorem flat_ward_shell_continuous (Q : ℝ) (i : Link) :
    Continuous (fun t => flatWardShell Q t i) := by unfold flatWardShell; fun_prop

private theorem middle_ambient_coord_cont {f : ℝ→FlatWardVector} (F : Continuous f) (i : Fin 4) :
    Continuous (fun t => middleAmbientCoord (f t) i) := by
  fin_cases i
  · exact F.fst
  · exact F.snd.fst
  · exact F.snd.snd.fst
  · exact F.snd.snd.snd

private theorem actual_middle_cut_frame_continuous (m p Q : ℝ) (u v : TipDirections)
    (e : ShellEdge) (s : Bool×Fin 3) :
    Continuous (fun t => (actualMiddleCutFrame m p Q u v e s t).det) := by
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have U := flat_ward_tip_continuous m u
  have V := flat_ward_tip_continuous p v
  have A := flat_ward_shell_continuous Q e.first
  have B := flat_ward_shell_continuous Q e.second
  have S := flat_ward_shell_continuous Q (middleFaceThird e s)
  fin_cases j
  · exact middle_ambient_coord_cont (A.sub U) i
  · exact middle_ambient_coord_cont (B.sub U) i
  · exact middle_ambient_coord_cont (V.sub U) i
  · exact middle_ambient_coord_cont (S.sub U) i

/-- For every registered coned hinge, the strict relative orientation
bits required by the positive-circuit chart remain true through an
open actual flat variation of the three tips. No rapidity assumed. -/
theorem actual_middle_crossing_signs_near_flat {x m y : ℝ} (W : x<m) (V : m<y)
    (Q : ℝ) (u v w : TipDirections) (e : ShellEdge) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      let xa := (actualMiddleCutFrame m x Q v u e (middleLeftFace e) t).det
      let xb := (actualMiddleCutFrame m x Q v u e (middleRightFace e) t).det
      let ya := (actualMiddleCutFrame m y Q v w e (middleLeftFace e) t).det
      let yb := (actualMiddleCutFrame m y Q v w e (middleRightFace e) t).det
      xa*xb<0 ∧ xa*ya<0 ∧ 0<xa*yb := by
  let xa t := (actualMiddleCutFrame m x Q v u e (middleLeftFace e) t).det
  let xb t := (actualMiddleCutFrame m x Q v u e (middleRightFace e) t).det
  let ya t := (actualMiddleCutFrame m y Q v w e (middleLeftFace e) t).det
  let yb t := (actualMiddleCutFrame m y Q v w e (middleRightFace e) t).det
  let S := middleShellOrientedVolume e.first e.second (middleFaceThird e (middleLeftFace e))
  obtain ⟨S2,HS⟩ := middle_actual_shell_opposite_faces e
  have S0 : S^2=1 := S2
  have Sa : xa 0=(x-m)*S := actual_middle_cut_frame_det_reference _ _ _ _ _ _ _
  have Sb : xb 0=(x-m)*(-S) := by unfold xb; rw [actual_middle_cut_frame_det_reference,HS]
  have Ta : ya 0=(y-m)*S := actual_middle_cut_frame_det_reference _ _ _ _ _ _ _
  have Tb : yb 0=(y-m)*(-S) := by unfold yb; rw [actual_middle_cut_frame_det_reference,HS]
  have i1 : xa 0*xb 0<0 := by
    rw [Sa,Sb,show (x-m)*S*((x-m)*(-S))=-(x-m)^2*S^2 by ring,S0,mul_one]
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr W.ne))
  have i2 : xa 0*ya 0<0 := by
    rw [Sa,Ta,show (x-m)*S*((y-m)*S)=(x-m)*(y-m)*S^2 by ring,S0,mul_one]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr W) (sub_pos.mpr V)
  have i3 : 0<xa 0*yb 0 := by
    rw [Sa,Tb,show (x-m)*S*((y-m)*(-S))=-((x-m)*(y-m))*S^2 by ring,S0,mul_one]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr W) (sub_pos.mpr V))
  have Ca : Continuous xa := actual_middle_cut_frame_continuous _ _ _ _ _ _ _
  have Cb : Continuous xb := actual_middle_cut_frame_continuous _ _ _ _ _ _ _
  have Da : Continuous ya := actual_middle_cut_frame_continuous _ _ _ _ _ _ _
  have Db : Continuous yb := actual_middle_cut_frame_continuous _ _ _ _ _ _ _
  exact ((Ca.mul Cb).continuousAt.eventually (eventually_lt_nhds i1)).and
    (((Ca.mul Da).continuousAt.eventually (eventually_lt_nhds i2)).and
      ((Ca.mul Db).continuousAt.eventually (eventually_gt_nhds i3)))

def actualFlatMiddleStepPoint (p q Q : ℝ) (u v : TipDirections) (t : ℝ) : TentVertex→FlatWardVector
  | .old => flatWardTip p u t
  | .new => flatWardTip q v t
  | .shell i => flatWardShell Q t i

def actualFlatMiddleStepSq (p q Q : ℝ) (u v : TipDirections) (t : ℝ) (i j : TentVertex) : ℝ :=
  flatWardSquaredEdge (actualFlatMiddleStepPoint p q Q u v t i) (actualFlatMiddleStepPoint p q Q u v t j)

theorem actual_flat_middle_shared_cone_data (x m y Q : ℝ) (u v w : TipDirections) (t : ℝ) (e : ShellEdge) :
    actualFlatMiddleStepSq x m Q u v t .new (.shell e.first)=
      actualFlatMiddleStepSq m y Q v w t .old (.shell e.first) ∧
    actualFlatMiddleStepSq x m Q u v t .new (.shell e.second)=
      actualFlatMiddleStepSq m y Q v w t .old (.shell e.second) ∧
    actualFlatMiddleStepSq x m Q u v t (.shell e.first) (.shell e.second)=
      actualFlatMiddleStepSq m y Q v w t (.shell e.first) (.shell e.second) :=
  ⟨rfl,rfl,rfl⟩

private theorem actual_middle_flat_step_point_initial (p q Q : ℝ) (u v : TipDirections) (i : TentVertex) :
    actualFlatMiddleStepPoint p q Q u v 0 i=realHeightPoint p q i := by
  cases i <;> simp [actualFlatMiddleStepPoint,realHeightPoint,flat_ward_tip_at_zero,
    flat_ward_shell_at_zero,actualShellVector]

theorem actual_middle_flat_step_sq_initial (p q Q : ℝ) (u v : TipDirections) (i j : TentVertex) :
    actualFlatMiddleStepSq p q Q u v 0 i j=referenceVaried (heightRegistration p q) i j := by
  rw [actual_all_height_length_read]
  unfold actualFlatMiddleStepSq
  rw [actual_middle_flat_step_point_initial,actual_middle_flat_step_point_initial]
  rfl

#print axioms middle_actual_incident_faces
#print axioms actual_middle_cut_frame_det_reference
#print axioms actual_middle_crossing_signs_near_flat
#print axioms actual_middle_flat_step_sq_initial
end
end SAQG.Causal.FacetTransport
