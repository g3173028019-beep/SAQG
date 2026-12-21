import Causal.ClosedInteriorHessian
import Causal.BoundaryAllHinges

/-! All 24 open hinges registered in the same actual squared edge
table as the five closed stars.  The fixed reference anchor is data,
not a license to alter the intrinsic simplex turns. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped BigOperators Topology
noncomputable section

inductive RegisteredOpenHinge
  | old (e : ShellEdge)
  | new (e : ShellEdge)
  | side (cap : Bool) (missing : Fin 3)
  deriving DecidableEq, Fintype

def RegisteredOpenHinge.hinge : RegisteredOpenHinge → TentHinge
  | .old e => .old e
  | .new e => .new e
  | .side c m => .side c m

def RegisteredOpenHinge.base : RegisteredOpenHinge → TentVertex
  | .old _ => .old
  | .new _ => .new
  | .side c _ => .shell (if c then .U else .V)

def RegisteredOpenHinge.edge : RegisteredOpenHinge → ShellEdge
  | .old e | .new e => e
  | .side _ m => .equatorial m

def RegisteredOpenHinge.ray0 : RegisteredOpenHinge → TentVertex
  | .old _ => .new
  | .new _ | .side _ _ => .old

def RegisteredOpenHinge.ray1 (h : RegisteredOpenHinge) (s : Bool×Fin 3) : TentVertex :=
  match h with
  | .old e | .new e => .shell (e.third s.1 s.2)
  | .side _ _ => .new

def RegisteredOpenHinge.frame (h : RegisteredOpenHinge) (s : Bool×Fin 3) : Fin 5→TentVertex :=
  ![h.base, .shell h.edge.first, .shell h.edge.second, h.ray0, h.ray1 s]

theorem actual_open_hinge_count : Fintype.card RegisteredOpenHinge=24 := by decide

theorem registered_open_frame_is_actual (h : RegisteredOpenHinge) (s : Bool×Fin 3) :
    s∈hingeCells h.hinge →
      Finset.univ.image (h.frame s) = tentSimplex s.1 s.2 ∧
      (Finset.univ.image (fun k : Fin 3 => h.frame s k.castSucc.castSucc)) = h.hinge.vertices := by
  revert h s
  decide

def registeredExteriorGramOf {K : Type*} [Field K] (sq : TentVertex→TentVertex→K)
    (h : RegisteredOpenHinge) (r s : TentVertex) : K :=
  let A (i j : TentVertex) := (sq h.base i+sq h.base j-sq i j)/2
  let i : TentVertex := .shell h.edge.first
  let j : TentVertex := .shell h.edge.second
  let δ := A i i*A j j-(A i j)^2
  A r s-(A j j*A r i*A i s-A i j*(A r i*A j s+A r j*A i s)+A i i*A r j*A j s)/δ

def registeredExteriorTangentDetOf {K : Type*} [Field K] (sq : TentVertex→TentVertex→K)
    (h : RegisteredOpenHinge) : K :=
  let A (i j : TentVertex) := (sq h.base i+sq h.base j-sq i j)/2
  let i : TentVertex := .shell h.edge.first
  let j : TentVertex := .shell h.edge.second
  A i i*A j j-(A i j)^2

def registeredExteriorGram (d : NorthLengthVariation) (h : RegisteredOpenHinge)
    (r s : TentVertex) : ℝ := registeredExteriorGramOf (referenceVaried d) h r s

theorem registered_exterior_gram_is_boundary_projection (d : NorthLengthVariation)
    (h : RegisteredOpenHinge) (r s : TentVertex) :
    registeredExteriorGram d h r s =
      localOpenGram (referenceVaried d) h.base (.shell h.edge.first) (.shell h.edge.second) r s := rfl

def registeredExteriorArea (d : NorthLengthVariation) (h : RegisteredOpenHinge) : ℝ :=
  hingeArea (referenceVaried d h.base (.shell h.edge.first))
    (referenceVaried d h.base (.shell h.edge.second))
    (referenceVaried d (.shell h.edge.first) (.shell h.edge.second))

def registeredExteriorLocalTurn (d : NorthLengthVariation) (h : RegisteredOpenHinge) (s : Bool×Fin 3) : ℝ :=
  canonicalGramTurn (registeredExteriorGram d h h.ray0 h.ray0)
    (registeredExteriorGram d h (h.ray1 s) (h.ray1 s))
    (registeredExteriorGram d h h.ray0 (h.ray1 s))

def registeredExteriorTurn (anchor : RegisteredOpenHinge→ℝ)
    (d : NorthLengthVariation) (h : RegisteredOpenHinge) : ℝ :=
  anchor h+∑ s ∈ hingeCells h.hinge, registeredExteriorLocalTurn d h s

def registeredExteriorAction (charge : ℝ) (anchor : RegisteredOpenHinge→ℝ)
    (d : NorthLengthVariation) : ℝ :=
  charge*∑ h : RegisteredOpenHinge, registeredExteriorArea d h*registeredExteriorTurn anchor d h

def registeredAnchorShift (charge : ℝ) (shift : RegisteredOpenHinge→ℝ) (d : NorthLengthVariation) : ℝ :=
  charge*∑ h : RegisteredOpenHinge, registeredExteriorArea d h*shift h

theorem registered_exterior_anchor_difference (charge : ℝ) (anchor shift : RegisteredOpenHinge→ℝ)
    (d : NorthLengthVariation) :
    registeredExteriorAction charge (fun h => anchor h+shift h) d =
      registeredExteriorAction charge anchor d+registeredAnchorShift charge shift d := by
  unfold registeredExteriorAction registeredAnchorShift registeredExteriorTurn
  simp only [add_right_comm (anchor _) (shift _) _,mul_add,Finset.sum_add_distrib]

theorem actual_open_area_is_constant_in_pole_direction (d : NorthLengthVariation)
    (h : RegisteredOpenHinge) (t : ℝ) :
    registeredExteriorArea (northLine d northPoleImpulse t) h=registeredExteriorArea d h := by
  unfold registeredExteriorArea
  rw [reference_length_line_value,reference_length_line_value,reference_length_line_value]
  have o (i : Link) : northPoleImpulse (oldLengthSlot i)=0 := by
    cases i <;> simp [northPoleImpulse,oldLengthSlot]
  have n (i : Link) : northPoleImpulse (newLengthSlot i)=0 := by
    cases i <;> simp [northPoleImpulse,newLengthSlot]
  cases h <;> simp [RegisteredOpenHinge.base,northLengthChange,o,n]

/-- An anchor change can change a same-end Hessian, but it has exactly
zero pole response, and thus zero mixed response with one pole slot. -/
theorem actual_open_constant_anchor_zero_pole_response (charge : ℝ) (shift : RegisteredOpenHinge→ℝ)
    (d : NorthLengthVariation) :
    HasDerivAt (fun t => registeredAnchorShift charge shift (northLine d northPoleImpulse t)) 0 0 := by
  have E (t : ℝ) : registeredAnchorShift charge shift (northLine d northPoleImpulse t)=
      registeredAnchorShift charge shift d := by
    unfold registeredAnchorShift
    simp only [actual_open_area_is_constant_in_pole_direction]
  exact (hasDerivAt_const (0:ℝ) (registeredAnchorShift charge shift d)).congr_of_eventuallyEq
    (Eventually.of_forall E)

abbrev AllRegisteredHinge := ClosedHingeIndex ⊕ RegisteredOpenHinge

def allRegisteredHinge : AllRegisteredHinge→TentHinge
  | .inl i => .pole (closedLink i)
  | .inr h => h.hinge

def registeredCellHinges (s : Bool×Fin 3) : Finset AllRegisteredHinge :=
  Finset.univ.filter fun h => s∈hingeCells (allRegisteredHinge h)

theorem actual_cell_has_ten_registered_hinges (s : Bool×Fin 3) :
    (registeredCellHinges s).card=10 := by
  revert s
  decide

#print axioms registered_open_frame_is_actual
#print axioms actual_open_constant_anchor_zero_pole_response
#print axioms actual_cell_has_ten_registered_hinges
end
end SAQG.Causal.FacetTransport
