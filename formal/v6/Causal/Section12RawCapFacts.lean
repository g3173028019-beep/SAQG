import Causal.Section12CapTurning
/-! Literal registered local turns with arbitrary distinct slopes on the two
sides of a common flat cut, and arbitrary four-direction probes of all three tips. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 520000
structure CapTriple where
  old : FlatWardVector
  mid : FlatWardVector
  new : FlatWardVector
  shell : Link→FlatWardVector

def slicePoints (o m : FlatWardVector) (s : Link→FlatWardVector) : TentVertex→FlatWardVector
  | .old=>o | .new=>m | .shell i=>s i

def edgeTable (p : TentVertex→FlatWardVector) (i j : TentVertex) := flatWardSquaredEdge (p i) (p j)

def sixCapData (m x y : FlatWardVector) (s : Link→FlatWardVector) (e : ShellEdge) : SixRays :=
  ![s e.first-m,s e.second-m,x,y,s (middleFaceThird e (middleLeftFace e))-m,s (middleFaceThird e (middleRightFace e))-m]

def normCapData (T : CapTriple) (w v : ℝ) (e : ShellEdge) :=
  sixCapData T.mid (w⁻¹•(T.old-T.mid)) (v⁻¹•(T.new-T.mid)) T.shell e

theorem add_cap_terms (a b c d : ℝ) (g : c+d=0) : (a+c)+(b+d)=a+b := by linarith
theorem left_native_cap_read (T : CapTriple) (e : ShellEdge) (a : RegisteredOpenHinge→ℝ) :
    let D:=sixCapData T.mid (T.old-T.mid) (T.new-T.mid) T.shell e
    middleFlatRegisteredTurn (edgeTable (slicePoints T.old T.mid T.shell)) a (.new e)=a (.new e)+
      (middleAmbientTurn (D 0) (D 1) (D 2) (D 4)+middleAmbientTurn (D 0) (D 1) (D 2) (D 5)) := by
  obtain ⟨EL,_,RL⟩:=middle_actual_incident_faces e
  have K : hingeCells (RegisteredOpenHinge.new e).hinge={middleLeftFace e,middleRightFace e} := EL
  dsimp only
  unfold middleFlatRegisteredTurn
  rw [K,Finset.sum_pair RL]
  let p:=slicePoints T.old T.mid T.shell
  exact congrArg (a (.new e)+·) (congrArg₂ (·+·)
    (middle_flat_local_turn_ambient p (.new e) (middleLeftFace e))
    (middle_flat_local_turn_ambient p (.new e) (middleRightFace e)))
theorem right_native_cap_read (T : CapTriple) (e : ShellEdge) (a : RegisteredOpenHinge→ℝ) :
    let D:=sixCapData T.mid (T.old-T.mid) (T.new-T.mid) T.shell e
    middleFlatRegisteredTurn (edgeTable (slicePoints T.mid T.new T.shell)) a (.old e)=a (.old e)+
      (middleAmbientTurn (D 0) (D 1) (D 3) (D 4)+middleAmbientTurn (D 0) (D 1) (D 3) (D 5)) := by
  obtain ⟨_,ER,RL⟩:=middle_actual_incident_faces e
  have K : hingeCells (RegisteredOpenHinge.old e).hinge={middleLeftFace e,middleRightFace e} := ER
  dsimp only
  unfold middleFlatRegisteredTurn
  rw [K,Finset.sum_pair RL]
  let p:=slicePoints T.mid T.new T.shell
  exact congrArg (a (.old e)+·) (congrArg₂ (·+·)
    (middle_flat_local_turn_ambient p (.old e) (middleLeftFace e))
    (middle_flat_local_turn_ambient p (.old e) (middleRightFace e)))

theorem raw_cap_scale {w v : ℝ} (W : 0<w) (V : 0<v) (a b x y l r : FlatWardVector) :
    (middleAmbientTurn a b (w⁻¹•x) l+middleAmbientTurn a b (w⁻¹•x) r)+
       (middleAmbientTurn a b (v⁻¹•y) l+middleAmbientTurn a b (v⁻¹•y) r)=
    (middleAmbientTurn a b x l+middleAmbientTurn a b x r)+(middleAmbientTurn a b y l+middleAmbientTurn a b y r) :=
  congrArg₂ (·+·) (congrArg₂ (·+·) (ambient_turn_scale (inv_pos.mpr W) a b x l)
    (ambient_turn_scale (inv_pos.mpr W) a b x r)) (congrArg₂ (·+·) (ambient_turn_scale (inv_pos.mpr V) a b y l)
    (ambient_turn_scale (inv_pos.mpr V) a b y r))

#print axioms left_native_cap_read
#print axioms right_native_cap_read
#print axioms raw_cap_scale
end
end SAQG.Causal.FacetTransport
