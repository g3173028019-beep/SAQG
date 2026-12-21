import Causal.OpenBoundary
import Mathlib.Tactic

/-! TeX 2021–22, 3417–3425, 3635–3659: fixed changes of the endpoint
adapted rapidities give only one-sided phases (and a constant from fixed
shell triangle areas). The entire Schur-mixed action is exactly unchanged,
with no selected length gauge or perturbation-size premise. -/
namespace SAQG.Causal
open scoped BigOperators
noncomputable section

def ShellEdge.first : ShellEdge → Link
  | .equatorial i => if i=0 then .E₂ else .E₁
  | .north i | .south i => equatorialVertex i

def ShellEdge.second : ShellEdge → Link
  | .equatorial i => if i=2 then .E₂ else .E₃
  | .north _ => .U
  | .south _ => .V

theorem shellEdge_pair (e : ShellEdge) :
    e.vertices = {e.first,e.second} := by cases e <;> rename_i i <;> revert i <;> decide

structure BoundaryAnchorChanges where
  old : ShellEdge → ℝ
  new : ShellEdge → ℝ
  side : Bool → Fin 3 → ℝ

def DevelopedWedge.realizedOldLengths (W : DevelopedWedge) (d : LinkData ℝ) : LinkData ℝ :=
  fun i => (W.projLength i)^2+(W.xColumn i)^2+d i

def DevelopedWedge.realizedNewLengths (W : DevelopedWedge) (d : LinkData ℝ) : LinkData ℝ :=
  fun i => (W.projLength i)^2+(W.yColumn i)^2+d i

def ShellEdge.actualConeArea (e : ShellEdge) (m : LinkData ℝ) (w : Link→Link→ℝ) : ℝ :=
  hingeArea (m e.first) (m e.second) (w e.first e.second)

def DevelopedWedge.sideFaceArea (W : DevelopedWedge) (c : Bool) (i : Fin 3) : ℝ :=
  let e := ShellEdge.equatorial i
  let p := if c then Link.U else Link.V
  hingeArea (W.shellSq e.first e.second) (W.shellSq e.first p) (W.shellSq e.second p)

def DevelopedWedge.anchorCounterterm (W : DevelopedWedge) (K : BoundaryAnchorChanges)
    (x y : LinkData ℝ) : ℝ :=
  W.geom.charge *
    ((∑ e : ShellEdge, K.old e*e.actualConeArea (W.realizedOldLengths x) W.shellSq) +
     (∑ e : ShellEdge, K.new e*e.actualConeArea (W.realizedNewLengths y) W.shellSq) +
     (∑ c : Bool, ∑ i : Fin 3, K.side c i*W.sideFaceArea c i))

/-- For any rectangular four endpoint variations, the entire fixed anchor
contribution to the mixed finite difference is zero. This includes shell
triangle terms and does not appeal to cancellation at a pole. -/
theorem DevelopedWedge.anchor_rectangular_zero (W : DevelopedWedge) (K : BoundaryAnchorChanges)
    (x₀ x₁ y₀ y₁ : LinkData ℝ) :
    W.anchorCounterterm K x₁ y₁ - W.anchorCounterterm K x₁ y₀ -
      W.anchorCounterterm K x₀ y₁ + W.anchorCounterterm K x₀ y₀ = 0 := by
  unfold anchorCounterterm
  ring

def DevelopedWedge.withChangedAnchors (W : DevelopedWedge)
    (B : LinkData ℝ → LinkData ℝ → ℝ) (K : BoundaryAnchorChanges) :
    LinkData ℝ → LinkData ℝ → ℝ := fun x y => B x y + W.anchorCounterterm K x y

theorem DevelopedWedge.real_anchor_changes_leave_pole_row (W : DevelopedWedge)
    (B : LinkData ℝ → LinkData ℝ → ℝ) (K : BoundaryAnchorChanges)
    (u : ℝ) (x y : LinkData ℝ) :
    deriv (fun p => W.tentAction (W.withChangedAnchors B K) p x y) u =
      deriv (fun p => W.tentAction B p x y) u := by
  rw [(W.action_derivative _ u x y).deriv, (W.action_derivative _ u x y).deriv]

def DevelopedWedge.reducedLengthAction (W : DevelopedWedge)
    (B : LinkData ℝ → LinkData ℝ → ℝ) (x y : LinkData ℝ) : ℝ :=
  W.tentAction B (W.poleSolution x y) x y

private def rectangularDifference (A : LinkData ℝ → LinkData ℝ → ℝ)
    (x₀ x₁ y₀ y₁ : LinkData ℝ) : ℝ :=
  A x₁ y₁ - A x₁ y₀ - A x₀ y₁ + A x₀ y₀

/-- The Schur reduction sees the chosen exterior frames in the end phases,
but not in its exact mixed interior transfer at any pair of cuts. -/
theorem DevelopedWedge.real_anchor_changes_leave_mixed_reduced_action (W : DevelopedWedge)
    (B : LinkData ℝ → LinkData ℝ → ℝ) (K : BoundaryAnchorChanges)
    (x₀ x₁ y₀ y₁ : LinkData ℝ) :
    rectangularDifference (W.reducedLengthAction (W.withChangedAnchors B K)) x₀ x₁ y₀ y₁ =
      rectangularDifference (W.reducedLengthAction B) x₀ x₁ y₀ y₁ := by
  simp only [rectangularDifference,reducedLengthAction,W.tent_schur_action,withChangedAnchors]
  linear_combination W.anchor_rectangular_zero K x₀ x₁ y₀ y₁

#print axioms DevelopedWedge.real_anchor_changes_leave_mixed_reduced_action

end
end SAQG.Causal

