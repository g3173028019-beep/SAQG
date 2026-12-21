import Causal.BoundaryAllHinges
import Mathlib.Tactic

/-! The local sign of the positively ordered spacelike-ray angle is fixed
by its Gram cross term. This does not construct a globally compatible
positive-circuit ordering across tetrahedra; it removes an independent
numeric sign once each wedge is in that ordered local chart. -/
namespace SAQG.Causal
open scoped Topology
open Filter
noncomputable section

def normalGramSign (g : ℝ) : ℝ := if g<0 then -1 else 1

def canonicalGramTurn (u v g : ℝ) : ℝ :=
  GramSignedTurn (normalGramSign g) u v g

theorem gram_cross_nonzero_of_strict_gap {u v g : ℝ}
    (hu : 0<u) (hv : 0<v) (gap : 0<g^2-u*v) : g≠0 := by
  intro e
  have m := mul_pos hu hv
  rw [e] at gap
  norm_num at gap
  linarith

private theorem sq_one_sign_cases {s : ℝ} (h : s^2=1) : s=1 ∨ s=(-1) := by
  have hm : (s-1)*(s+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hm with h₁ | h₂
  · exact Or.inl (sub_eq_zero.mp h₁)
  · exact Or.inr (by linarith)

theorem sign_is_actual_cross_gram (sx sy x y rx ry : ℝ)
    (hx : 0<rx) (hy : 0<ry) (ssx : sx^2=1) (ssy : sy^2=1) :
    normalGramSign (lorentzDot (spacelikeRay rx sx x) (spacelikeRay ry sy y)) = sx*sy := by
  have hp := mul_pos (mul_pos hx hy) (Real.cosh_pos (y-x))
  rw [spacelike_gram]
  rcases sq_one_sign_cases ssx with rfl | rfl <;>
    rcases sq_one_sign_cases ssy with rfl | rfl <;>
    simp only [normalGramSign,mul_one,mul_neg,neg_mul,neg_neg] <;>
    simp [hp,not_lt_of_ge hp.le]

theorem canonical_turn_from_positive_circuit (x y rx ry sx sy : ℝ)
    (hx : 0<rx) (hy : 0<ry) (ssx : sx^2=1) (ssy : sy^2=1)
    (ord : 0 < orientedDet (spacelikeRay rx sx x) (spacelikeRay ry sy y)) :
    canonicalGramTurn
      (lorentzDot (spacelikeRay rx sx x) (spacelikeRay rx sx x))
      (lorentzDot (spacelikeRay ry sy y) (spacelikeRay ry sy y))
      (lorentzDot (spacelikeRay rx sx x) (spacelikeRay ry sy y)) = y-x := by
  unfold canonicalGramTurn
  rw [sign_is_actual_cross_gram sx sy x y rx ry hx hy ssx ssy]
  exact signed_turn_from_normal_gram x y rx ry hx hy sx sy ssx ssy ord

theorem normal_gram_sign_eventually_constant {g : ℝ→ℝ} {t : ℝ}
    (C : ContinuousAt g t) (nz : g t≠0) :
    (fun p => normalGramSign (g p)) =ᶠ[nhds t] fun _ => normalGramSign (g t) := by
  rcases lt_or_gt_of_ne nz with h | h
  · filter_upwards [C.eventually (eventually_lt_nhds h)] with p hp
    simp [normalGramSign,h,hp]
  · filter_upwards [C.eventually (eventually_gt_nhds h)] with p hp
    simp [normalGramSign,not_lt_of_gt h,not_lt_of_gt hp]

theorem canonical_gram_turn_derivative {u v g : ℝ→ℝ} {du dv dg t : ℝ}
    (hu : 0<u t) (hv : 0<v t) (gap : 0<g t^2-u t*v t)
    (DU : HasDerivAt u du t) (DV : HasDerivAt v dv t) (DG : HasDerivAt g dg t) :
    let sign := normalGramSign (g t)
    HasDerivAt (fun p => canonicalGramTurn (u p) (v p) (g p))
      ((√(1+(gramTurnRatio sign (u t) (v t) (g t))^2))⁻¹ *
        gramTurnRatioVariation sign (u t) (v t) (g t) du dv dg) t := by
  have ev := normal_gram_sign_eventually_constant DG.continuousAt
    (gram_cross_nonzero_of_strict_gap hu hv gap)
  refine (gram_signed_turn_derivative (sign := normalGramSign (g t))
    hu hv gap DU DV DG).congr_of_eventuallyEq ?_
  filter_upwards [ev] with p hp
  unfold canonicalGramTurn
  rw [hp]

def localOpenGram (sq : TentVertex→TentVertex→ℝ) (base i j r s : TentVertex) : ℝ :=
  coneProjection (apexGram sq base) i j r s

def DevelopedWedge.gramAssignedOpenBranch (W : DevelopedWedge) (δ : WedgeDelta)
    (A : BoundaryAnchorChanges) (t₀ : ℝ) : OpenHingeBranch where
  anchor := A
  oldSign := fun e c m => normalGramSign (localOpenGram (W.tentSq δ t₀)
    .old (.shell e.first) (.shell e.second) .new (.shell (e.third c m)))
  newSign := fun e c m => normalGramSign (localOpenGram (W.tentSq δ t₀)
    .new (.shell e.first) (.shell e.second) .old (.shell (e.third c m)))
  sideSign := fun c m =>
    let e := ShellEdge.equatorial m
    normalGramSign (localOpenGram (W.tentSq δ t₀)
      (.shell (if c then .U else .V)) (.shell e.first) (.shell e.second) .old .new)

#print axioms canonical_turn_from_positive_circuit
#print axioms canonical_gram_turn_derivative

end
end SAQG.Causal

