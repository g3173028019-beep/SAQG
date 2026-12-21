import Causal.AmbientMiddleTurnLaw
import Causal.ActualAllHeightSpacelikeRays

/-! All nine actual common cone hinges have zero combined intrinsic
angle on the genuine developed-flat three-tip variation. The two
constant reference anchors are explicit and cancel when matched. -/
namespace SAQG.Causal.FacetTransport
open Matrix Filter
open scoped Matrix Topology BigOperators
noncomputable section
set_option maxHeartbeats 245000

structure MiddleTurnPath where
  lo : ℝ
  mid : ℝ
  hi : ℝ
  Q : ℝ
  zlo : TipDirections
  zmid : TipDirections
  zhi : TipDirections
  edge : ShellEdge

namespace MiddleTurnPath

def p (D : MiddleTurnPath) (t : ℝ) : TentVertex→FlatWardVector :=
  actualFlatMiddleStepPoint D.lo D.mid D.Q D.zlo D.zmid t
def q (D : MiddleTurnPath) (t : ℝ) : TentVertex→FlatWardVector :=
  actualFlatMiddleStepPoint D.mid D.hi D.Q D.zmid D.zhi t
def along (D : MiddleTurnPath) (t : ℝ) (i : TentVertex) : FlatWardVector := D.p t i-D.p t .new
def ahead (D : MiddleTurnPath) (t : ℝ) (i : TentVertex) : FlatWardVector := D.q t i-D.q t .old

def a (D : MiddleTurnPath) (t : ℝ) := D.along t (.shell D.edge.first)
def b (D : MiddleTurnPath) (t : ℝ) := D.along t (.shell D.edge.second)
def x (D : MiddleTurnPath) (t : ℝ) := D.along t .old
def y (D : MiddleTurnPath) (t : ℝ) := D.ahead t .new
def l (D : MiddleTurnPath) (t : ℝ) :=
  D.along t (.shell (middleFaceThird D.edge (middleLeftFace D.edge)))
def r (D : MiddleTurnPath) (t : ℝ) :=
  D.along t (.shell (middleFaceThird D.edge (middleRightFace D.edge)))

def sqL (D : MiddleTurnPath) (t : ℝ) : TentVertex→TentVertex→ℝ :=
  fun i j => flatWardSquaredEdge (D.p t i) (D.p t j)
def sqR (D : MiddleTurnPath) (t : ℝ) : TentVertex→TentVertex→ℝ :=
  fun i j => flatWardSquaredEdge (D.q t i) (D.q t j)

private theorem left_lengths_at_zero (D : MiddleTurnPath) :
    D.sqL 0=referenceVaried (heightRegistration D.lo D.mid) :=
  funext fun i => funext fun j => actual_middle_flat_step_sq_initial _ _ _ _ _ i j

private theorem right_lengths_at_zero (D : MiddleTurnPath) :
    D.sqR 0=referenceVaried (heightRegistration D.mid D.hi) :=
  funext fun i => funext fun j => actual_middle_flat_step_sq_initial _ _ _ _ _ i j

private theorem projected_left_readback (D : MiddleTurnPath) (t : ℝ) (i j : TentVertex) :
    registeredExteriorGramOf (D.sqL t) (.new D.edge) i j =
      middleProjectedGram (D.a t) (D.b t) (D.along t i) (D.along t j) :=
  middle_exterior_projection_is_ambient (D.p t) (.new D.edge) i j

private theorem projected_right_readback (D : MiddleTurnPath) (t : ℝ) (i j : TentVertex) :
    registeredExteriorGramOf (D.sqR t) (.old D.edge) i j =
      middleProjectedGram (D.a t) (D.b t) (D.ahead t i) (D.ahead t j) :=
  middle_exterior_projection_is_ambient (D.q t) (.old D.edge) i j

private theorem left_start_continuous (D : MiddleTurnPath) (i : TentVertex) :
    Continuous (fun t => D.p t i) := by
  cases i <;> unfold p actualFlatMiddleStepPoint flatWardTip flatWardShell <;> fun_prop

private theorem right_start_continuous (D : MiddleTurnPath) (i : TentVertex) :
    Continuous (fun t => D.q t i) := by
  cases i <;> unfold q actualFlatMiddleStepPoint flatWardTip flatWardShell <;> fun_prop

private theorem along_continuous (D : MiddleTurnPath) (i : TentVertex) :
    Continuous (fun t => D.along t i) := (D.left_start_continuous i).sub (D.left_start_continuous .new)

private theorem ahead_continuous (D : MiddleTurnPath) (i : TentVertex) :
    Continuous (fun t => D.ahead t i) := (D.right_start_continuous i).sub (D.right_start_continuous .old)

structure Strict (D : MiddleTurnPath) (t : ℝ) : Prop where
  tangent : 0<middleTangentGram (D.a t) (D.b t)
  oldRay : 0<middleProjectedGram (D.a t) (D.b t) (D.x t) (D.x t)
  newRay : 0<middleProjectedGram (D.a t) (D.b t) (D.y t) (D.y t)
  leftRay : 0<middleProjectedGram (D.a t) (D.b t) (D.l t) (D.l t)
  rightRay : 0<middleProjectedGram (D.a t) (D.b t) (D.r t) (D.r t)
  gap : 0<middleProjectedGap (D.a t) (D.b t) (D.x t) (D.l t)

theorem strict_initial (D : MiddleTurnPath) (A : 1≤D.lo) (X : D.lo<D.mid)
    (Y : D.mid<D.hi) (B : D.hi≤3) : D.Strict 0 := by
  let e := D.edge
  let L := middleLeftFace e
  let R := middleRightFace e
  let l' := TentVertex.shell (middleFaceThird e L)
  let r' := TentVertex.shell (middleFaceThird e R)
  obtain ⟨IL,IR,_⟩ := middle_actual_incident_faces e
  have IL₁ : L∈hingeCells (.new e) := by rw [IL]; exact Finset.mem_insert_self _ _
  have IL₂ : R∈hingeCells (.new e) := by rw [IL]; simp [R]
  have IR₁ : L∈hingeCells (.old e) := by rw [IR]; exact Finset.mem_insert_self _ _
  have O := actual_all_height_exterior_branch A X (Y.le.trans B)
  have P := actual_all_height_exterior_branch (A.trans X.le) Y B
  have H : registeredExteriorTangentDet (heightRegistration D.lo D.mid) (.new e) =
      middleTangentGram (D.a 0) (D.b 0) := by
    have T := middle_exterior_tangent_is_ambient (D.p 0) (.new e)
    change registeredExteriorTangentDetOf (D.sqL 0) (.new e)=_ at T
    rw [D.left_lengths_at_zero] at T
    exact T
  have J (i j : TentVertex) : registeredExteriorGramOf (referenceVaried (heightRegistration D.lo D.mid))
      (.new e) i j=middleProjectedGram (D.a 0) (D.b 0) (D.along 0 i) (D.along 0 j) := by
    have T := D.projected_left_readback 0 i j
    rw [D.left_lengths_at_zero] at T
    exact T
  have K (i j : TentVertex) : registeredExteriorGramOf (referenceVaried (heightRegistration D.mid D.hi))
      (.old e) i j=middleProjectedGram (D.a 0) (D.b 0) (D.ahead 0 i) (D.ahead 0 j) := by
    have T := D.projected_right_readback 0 i j
    rw [D.right_lengths_at_zero] at T
    exact T
  obtain ⟨RR,LL,GG⟩ := (O (.new e)).2 L IL₁
  obtain ⟨_,NN,_⟩ := (O (.new e)).2 R IL₂
  obtain ⟨SS,_,_⟩ := (P (.old e)).2 L IR₁
  have T : 0<middleTangentGram (D.a 0) (D.b 0) := by rw [← H]; exact (O (.new e)).1
  have Xr : 0<middleProjectedGram (D.a 0) (D.b 0) (D.x 0) (D.x 0) := by
    change 0<middleProjectedGram (D.a 0) (D.b 0) (D.along 0 .old) (D.along 0 .old)
    rw [← J .old .old]
    exact RR
  have Yr : 0<middleProjectedGram (D.a 0) (D.b 0) (D.y 0) (D.y 0) := by
    change 0<middleProjectedGram (D.a 0) (D.b 0) (D.ahead 0 .new) (D.ahead 0 .new)
    rw [← K .new .new]
    exact SS
  have Lr : 0<middleProjectedGram (D.a 0) (D.b 0) (D.l 0) (D.l 0) := by
    change 0<middleProjectedGram (D.a 0) (D.b 0) (D.along 0 l') (D.along 0 l')
    rw [← J l' l']
    exact LL
  have Nr : 0<middleProjectedGram (D.a 0) (D.b 0) (D.r 0) (D.r 0) := by
    change 0<middleProjectedGram (D.a 0) (D.b 0) (D.along 0 r') (D.along 0 r')
    rw [← J r' r']
    exact NN
  have G : 0<middleProjectedGap (D.a 0) (D.b 0) (D.x 0) (D.l 0) := by
    unfold middleProjectedGap x l
    rw [← J .old l',← J .old .old,← J l' l']
    exact GG
  exact ⟨T,Xr,Yr,Lr,Nr,G⟩

theorem strict_near_initial (D : MiddleTurnPath) (I : D.Strict 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), D.Strict t := by
  have A : Continuous D.a := D.along_continuous _
  have B : Continuous D.b := D.along_continuous _
  have X : Continuous D.x := D.along_continuous _
  have Y : Continuous D.y := D.ahead_continuous _
  have L : Continuous D.l := D.along_continuous _
  have R : Continuous D.r := D.along_continuous _
  have cont (d f : ℝ→FlatWardVector) (Hd : Continuous d) (Hf : Continuous f) :
      ContinuousAt (fun t => middleProjectedGram (D.a t) (D.b t) (d t) (f t)) 0 :=
    middle_proj_continuousAt A B Hd Hf I.tangent.ne'
  have Gc : ContinuousAt (fun t => middleProjectedGap (D.a t) (D.b t) (D.x t) (D.l t)) 0 :=
    ((cont D.x D.l X L).pow 2).sub ((cont D.x D.x X X).mul (cont D.l D.l L L))
  filter_upwards [(middle_tangent_continuous A B).continuousAt.eventually (eventually_gt_nhds I.tangent),
    (cont D.x D.x X X).eventually (eventually_gt_nhds I.oldRay),
    (cont D.y D.y Y Y).eventually (eventually_gt_nhds I.newRay),
    (cont D.l D.l L L).eventually (eventually_gt_nhds I.leftRay),
    (cont D.r D.r R R).eventually (eventually_gt_nhds I.rightRay),
    Gc.eventually (eventually_gt_nhds I.gap)] with t A' X' Y' L' R' G'
  exact ⟨A',X',Y',L',R',G'⟩

private theorem turn_left_readback (D : MiddleTurnPath) (α : RegisteredOpenHinge→ℝ) (t : ℝ) :
    middleFlatRegisteredTurn (D.sqL t) α (.new D.edge) =
    α (.new D.edge)+(middleAmbientTurn (D.a t) (D.b t) (D.x t) (D.l t)+
      middleAmbientTurn (D.a t) (D.b t) (D.x t) (D.r t)) := by
  obtain ⟨EL,_,RL⟩ := middle_actual_incident_faces D.edge
  have K : hingeCells (RegisteredOpenHinge.new D.edge).hinge={middleLeftFace D.edge,middleRightFace D.edge} := EL
  unfold middleFlatRegisteredTurn
  rw [K,Finset.sum_pair RL]
  exact congrArg (α (.new D.edge)+·) (congrArg₂ (·+·)
    (middle_flat_local_turn_ambient (D.p t) (.new D.edge) (middleLeftFace D.edge))
    (middle_flat_local_turn_ambient (D.p t) (.new D.edge) (middleRightFace D.edge)))

private theorem turn_right_readback (D : MiddleTurnPath) (β : RegisteredOpenHinge→ℝ) (t : ℝ) :
    middleFlatRegisteredTurn (D.sqR t) β (.old D.edge) =
    β (.old D.edge)+(middleAmbientTurn (D.a t) (D.b t) (D.y t) (D.l t)+
      middleAmbientTurn (D.a t) (D.b t) (D.y t) (D.r t)) := by
  obtain ⟨_,ER,RL⟩ := middle_actual_incident_faces D.edge
  have K : hingeCells (RegisteredOpenHinge.old D.edge).hinge={middleLeftFace D.edge,middleRightFace D.edge} := ER
  unfold middleFlatRegisteredTurn
  rw [K,Finset.sum_pair RL]
  exact congrArg (β (.old D.edge)+·) (congrArg₂ (·+·)
    (middle_flat_local_turn_ambient (D.q t) (.old D.edge) (middleLeftFace D.edge))
    (middle_flat_local_turn_ambient (D.q t) (.old D.edge) (middleRightFace D.edge)))

theorem matching_turn_sum (D : MiddleTurnPath) (A : 1≤D.lo) (X : D.lo<D.mid)
    (Y : D.mid<D.hi) (B : D.hi≤3) (α β : RegisteredOpenHinge→ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      middleFlatRegisteredTurn (D.sqL t) α (.new D.edge)+
      middleFlatRegisteredTurn (D.sqR t) β (.old D.edge)=α (.new D.edge)+β (.old D.edge) := by
  have H := actual_middle_crossing_signs_near_flat X Y D.Q D.zlo D.zmid D.zhi D.edge
  filter_upwards [D.strict_near_initial (D.strict_initial A X Y B),H] with t I J
  have K := ambient_middle_four_turns_cancel (D.a t) (D.b t) (D.x t) (D.y t) (D.l t) (D.r t)
    I.tangent.ne' I.oldRay I.newRay I.leftRay I.rightRay I.gap J.1 J.2.1 J.2.2
  rw [D.turn_left_readback α t,D.turn_right_readback β t]
  linarith

end MiddleTurnPath

theorem actual_middle_registered_turns_cancel_near_flat {x m y : ℝ}
    (X : 1≤x) (W : x<m) (V : m<y) (Y : y≤3)
    (Q : ℝ) (u v w : TipDirections) (e : ShellEdge)
    (α β : RegisteredOpenHinge→ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      middleFlatRegisteredTurn (actualFlatMiddleStepSq x m Q u v t) α (.new e)+
      middleFlatRegisteredTurn (actualFlatMiddleStepSq m y Q v w t) β (.old e)
      =α (.new e)+β (.old e) :=
  MiddleTurnPath.matching_turn_sum ⟨x,m,y,Q,u,v,w,e⟩ X W V Y α β

theorem actual_middle_registered_turns_cancel_matched_anchors {x m y : ℝ}
    (X : 1≤x) (W : x<m) (V : m<y) (Y : y≤3) (Q : ℝ)
    (u v w : TipDirections) (e : ShellEdge) (α β : RegisteredOpenHinge→ℝ)
    (A : α (.new e)+β (.old e)=0) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      middleFlatRegisteredTurn (actualFlatMiddleStepSq x m Q u v t) α (.new e)+
      middleFlatRegisteredTurn (actualFlatMiddleStepSq m y Q v w t) β (.old e)=0 := by
  simpa only [A] using actual_middle_registered_turns_cancel_near_flat X W V Y Q u v w e α β

theorem actual_all_middle_registered_turns_cancel_on_one_neighborhood {x m y : ℝ}
    (X : 1≤x) (W : x<m) (V : m<y) (Y : y≤3) (Q : ℝ)
    (u v w : TipDirections) (α β : RegisteredOpenHinge→ℝ)
    (A : ∀ e, α (.new e)+β (.old e)=0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ e : ShellEdge,
      middleFlatRegisteredTurn (actualFlatMiddleStepSq x m Q u v t) α (.new e)+
      middleFlatRegisteredTurn (actualFlatMiddleStepSq m y Q v w t) β (.old e)=0 := by
  refine Filter.eventually_all.2 fun e => ?_
  exact actual_middle_registered_turns_cancel_matched_anchors X W V Y Q u v w e α β (A e)

#print axioms MiddleTurnPath.strict_initial
#print axioms actual_middle_registered_turns_cancel_matched_anchors
#print axioms actual_all_middle_registered_turns_cancel_on_one_neighborhood
end
end SAQG.Causal.FacetTransport
