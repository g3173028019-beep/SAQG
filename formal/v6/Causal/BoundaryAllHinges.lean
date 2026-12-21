import Causal.BoundaryGram
import Causal.BoundaryAnchor
import Mathlib.Tactic

/-! Every open hinge of the two-bipyramid tent move, with its actual
incidence and all analytic square-length and angle inputs. Exterior anchor
offset and the honestly oriented signs must be selected in the branch. -/
namespace SAQG.Causal
open scoped BigOperators
noncomputable section

/-- The remaining equatorial vertex if the pair misses m and contains i.
Only called on an incident shell face. -/
def remainingEquator (m i : Fin 3) : Link :=
  if m≠0 ∧ i≠0 then .E₁ else if m≠1 ∧ i≠1 then .E₂ else .E₃

def ShellEdge.third (e : ShellEdge) (cap : Bool) (m : Fin 3) : Link :=
  match e with
  | .equatorial _ => if cap then .U else .V
  | .north i | .south i => remainingEquator m i

theorem shellFace_incident_edge_split (e : ShellEdge) (cap : Bool) (m : Fin 3)
    (h : e.vertices ⊆ shellFace cap m) :
    (e.third cap m ∉ e.vertices) ∧ shellFace cap m = insert (e.third cap m) e.vertices := by
  revert h cap m
  cases e <;> rename_i i <;> revert i <;> decide

theorem old_hinge_incident_cell (e : ShellEdge) (cap : Bool) (m : Fin 3) :
    (cap,m) ∈ hingeCells (.old e) ↔ e.vertices ⊆ shellFace cap m := by
  cases e <;> rename_i i <;> revert i cap m <;> decide

theorem new_hinge_incident_cell (e : ShellEdge) (cap : Bool) (m : Fin 3) :
    (cap,m) ∈ hingeCells (.new e) ↔ e.vertices ⊆ shellFace cap m := by
  cases e <;> rename_i i <;> revert i cap m <;> decide

def localOpenTurn (sq : TentVertex→TentVertex→ℝ) (sign : ℝ)
    (base i j r s : TentVertex) : ℝ :=
  let P := coneProjection (apexGram sq base) i j
  GramSignedTurn sign (P r r) (P s s) (P r s)

/-- One branch realization for each open hinge. The numeric sign is a
positive-circuit input assigned separately for each incident simplex. -/
structure OpenHingeBranch where
  oldSign : ShellEdge → Bool → Fin 3 → ℝ
  newSign : ShellEdge → Bool → Fin 3 → ℝ
  sideSign : Bool → Fin 3 → ℝ
  anchor : BoundaryAnchorChanges

def DevelopedWedge.oldOpenTurn (W : DevelopedWedge) (δ : WedgeDelta)
    (br : OpenHingeBranch) (e : ShellEdge) (t : ℝ) : ℝ :=
  br.anchor.old e+∑ cm ∈ hingeCells (.old e),
    localOpenTurn (W.tentSq δ t) (br.oldSign e cm.1 cm.2)
      .old (.shell e.first) (.shell e.second) .new (.shell (e.third cm.1 cm.2))

def DevelopedWedge.newOpenTurn (W : DevelopedWedge) (δ : WedgeDelta)
    (br : OpenHingeBranch) (e : ShellEdge) (t : ℝ) : ℝ :=
  br.anchor.new e+∑ cm ∈ hingeCells (.new e),
    localOpenTurn (W.tentSq δ t) (br.newSign e cm.1 cm.2)
      .new (.shell e.first) (.shell e.second) .old (.shell (e.third cm.1 cm.2))

def DevelopedWedge.sideOpenTurn (W : DevelopedWedge) (δ : WedgeDelta)
    (br : OpenHingeBranch) (c : Bool) (m : Fin 3) (t : ℝ) : ℝ :=
  let e := ShellEdge.equatorial m
  br.anchor.side c m+
    localOpenTurn (W.tentSq δ t) (br.sideSign c m)
      (.shell (if c then .U else .V)) (.shell e.first) (.shell e.second) .old .new

/-- All 24 open hinge contributions of the actual finite move, independent
of which lens is used for the interior pole Schur derivative. -/
def DevelopedWedge.exteriorLengthAction (W : DevelopedWedge) (δ : WedgeDelta)
    (br : OpenHingeBranch) (t : ℝ) : ℝ :=
  W.geom.charge *
    ((∑ e : ShellEdge, e.actualConeArea (δ.mOld W.xColumn W.projLength t) W.shellSq *
      W.oldOpenTurn δ br e t) +
     (∑ e : ShellEdge, e.actualConeArea (δ.mNew W.geom.D W.xColumn W.projLength t) W.shellSq *
      W.newOpenTurn δ br e t) +
     (∑ c : Bool, ∑ m : Fin 3, W.sideFaceArea c m * W.sideOpenTurn δ br c m t))

def BoundaryAnchorChanges.add (A B : BoundaryAnchorChanges) : BoundaryAnchorChanges :=
  ⟨fun e => A.old e+B.old e, fun e => A.new e+B.new e,
    fun c m => A.side c m+B.side c m⟩

/-- A length realization of the endpoint-shift counterterm, not an
arbitrary extra boundary polynomial. Exact at all independently varied
tent lengths where the resulting spacelike branch is valid. -/
theorem DevelopedWedge.exterior_action_realizes_anchor_changes
    (W : DevelopedWedge) (δ : WedgeDelta) (br : OpenHingeBranch)
    (sh : BoundaryAnchorChanges) (t : ℝ) :
    W.exteriorLengthAction δ {br with anchor := br.anchor.add sh} t -
      W.exteriorLengthAction δ br t =
    W.anchorCounterterm sh (fun e => t*δ.old e) (fun e => t*δ.new e) := by
  unfold exteriorLengthAction anchorCounterterm
  simp only [oldOpenTurn,newOpenTurn,sideOpenTurn,BoundaryAnchorChanges.add]
  have ev : δ.mNew W.geom.D W.xColumn W.projLength t =
      W.realizedNewLengths (fun e => t*δ.new e) := by
    funext i
    have e := congrFun W.shifted_column i
    change W.xColumn i+W.geom.D=W.yColumn i at e
    simp only [WedgeDelta.mNew,realizedNewLengths,e]
  have ev₀ : δ.mOld W.xColumn W.projLength t =
      W.realizedOldLengths (fun e => t*δ.old e) := rfl
  rw [←ev, ←ev₀]
  simp only [mul_add, Finset.sum_add_distrib, mul_comm (sh.old _),
    mul_comm (sh.new _), mul_comm (sh.side _ _)]
  ring

#print axioms shellFace_incident_edge_split
#print axioms DevelopedWedge.exterior_action_realizes_anchor_changes

end
end SAQG.Causal

