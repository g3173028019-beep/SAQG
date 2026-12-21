import Causal.NativeFacetTransport
import Causal.BoundaryGram
import Causal.OpenBoundary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! §§8.3, 12.1: the three actual north-cap simplices around the
tent-pole/U hinge. The circuit is an oriented holonomy computation, not a
directed cycle of the future time order. Native coordinates are assigned once
per cell; the two facet markings in a cell use that same coordinate system. -/
namespace SAQG.Causal.FacetTransport
open Matrix
open scoped Matrix BigOperators
noncomputable section

def northEquator (i : Fin 3) : Link :=
  if i=0 then .E₁ else if i=1 then .E₂ else .E₃

def northSharedMark (k : Fin 3) (after : Bool) (i : Fin 5) : TentVertex :=
  if i=0 then .old else if i=1 then .new else if i=2 then .shell .U else
    if i=3 then .shell (northEquator (k+2)) else
      .shell (northEquator (if after then k else k+1))

def nextNorth (k : Fin 3) : Fin 3 := k+1

theorem north_circuit_actual_incidence (k : Fin 3) :
    Finset.univ.image (northSharedMark k false)=tentSimplex true k ∧
    Finset.univ.image (northSharedMark k true)=tentSimplex true (nextNorth k) := by
  revert k
  decide

theorem north_circuit_same_four_marks (k : Fin 3) (i : Fin 4) :
    northSharedMark k false i.castSucc=northSharedMark k true i.castSucc := by
  fin_cases i <;> rfl

def northMarkedLengths (sq : TentVertex→TentVertex→ℝ) (k : Fin 3) (after : Bool) :
    Fin 5→Fin 5→ℝ :=
  fun i j => sq (northSharedMark k after i) (northSharedMark k after j)

theorem north_circuit_real_length_registration (sq : TentVertex→TentVertex→ℝ)
    (k : Fin 3) (i j : Fin 4) :
    northMarkedLengths sq k false i.castSucc j.castSucc =
      northMarkedLengths sq k true i.castSucc j.castSucc := by
  unfold northMarkedLengths
  rw [north_circuit_same_four_marks k i,north_circuit_same_four_marks k j]

structure NorthRing (sq : TentVertex→TentVertex→ℝ) where
  localVertex : Fin 3 → TentVertex → V4
  fromFacet : ∀ k, RegisteredFacet (northMarkedLengths sq k false)
  intoFacet : ∀ k, RegisteredFacet (northMarkedLengths sq k true)
  orientation : ∀ k, 0 < (fromFacet k).facet.frame.det*(intoFacet k).facet.frame.det
  registered_from : ∀ k i, (fromFacet k).facet.points i =
    localVertex k (northSharedMark k false i.castSucc)
  registered_into : ∀ k i, (intoFacet k).facet.points i =
    localVertex (nextNorth k) (northSharedMark k true i.castSucc)

variable {sq : TentVertex→TentVertex→ℝ}

def NorthRing.linear (R : NorthRing sq) (k : Fin 3) : M4 :=
  transition (R.fromFacet k).facet (R.intoFacet k).facet
def NorthRing.affine (R : NorthRing sq) (k : Fin 3) : V4→V4 :=
  transport (R.fromFacet k).facet (R.intoFacet k).facet

theorem NorthRing.actual_crossing (R : NorthRing sq) (k : Fin 3) :
    (R.linear k)ᵀ*eta4*R.linear k=eta4 ∧ (R.linear k).det=1 ∧
    (∀ i : Fin 4, R.affine k (R.localVertex k (northSharedMark k false i.castSucc)) =
      R.localVertex (nextNorth k) (northSharedMark k false i.castSucc)) ∧
    R.linear k *ᵥ (R.fromFacet k).facet.normal=(R.intoFacet k).facet.normal := by
  obtain ⟨hF,hdet,hV,hN⟩ := registered_transition_preserves_lorentz (R.fromFacet k)
    (R.intoFacet k) (north_circuit_real_length_registration sq k) (R.orientation k)
  refine ⟨hF,hdet,fun i => ?_,hN⟩
  change transport (R.fromFacet k).facet (R.intoFacet k).facet _=_
  rw [←R.registered_from k i,hV,R.registered_into k i,←north_circuit_same_four_marks k i]

theorem NorthRing.actual_crossing_reversed (R : NorthRing sq) (k : Fin 3) (p : V4) :
    transport (R.intoFacet k).facet (R.fromFacet k).facet (R.affine k p)=p :=
  transport_reverse (R.fromFacet k).facet (R.intoFacet k).facet p

def hingeMark (i : Fin 3) : TentVertex :=
  if i=0 then .old else if i=1 then .new else .shell .U

theorem north_shared_hinge_label (k : Fin 3) (i : Fin 3) :
    northSharedMark k false i.castSucc.castSucc=hingeMark i := by
  fin_cases i <;> rfl

def NorthRing.holonomy (R : NorthRing sq) : V4→V4 :=
  fun p => R.affine 2 (R.affine 1 (R.affine 0 p))

theorem NorthRing.actual_hinge_point_fixed (R : NorthRing sq) (i : Fin 3) :
    R.holonomy (R.localVertex 0 (hingeMark i))=R.localVertex 0 (hingeMark i) := by
  have move (k : Fin 3) : R.affine k (R.localVertex k (hingeMark i))=
      R.localVertex (nextNorth k) (hingeMark i) := by
    have h := (R.actual_crossing k).2.2.1 i.castSucc
    rw [north_shared_hinge_label] at h
    exact h
  change R.affine 2 (R.affine 1 (R.affine 0 _))=_
  have h01 : nextNorth 0=1 := rfl
  have h12 : nextNorth 1=2 := rfl
  have h20 : nextNorth 2=0 := rfl
  rw [move 0,h01,move 1,h12,move 2,h20]

/-- The above actual ring predicates are instantiated by the original
eleven-variable length table, not a second independent hinge array. -/
abbrev DevelopedNorthRing (W : DevelopedWedge) (δ : WedgeDelta) (t : ℝ) :=
  NorthRing (W.tentSq δ t)

theorem actual_north_tent_holonomy_fixes_its_three_marked_vertices
    (W : DevelopedWedge) (δ : WedgeDelta) (t : ℝ) (R : DevelopedNorthRing W δ t)
    (i : Fin 3) :
    R.holonomy (R.localVertex 0 (hingeMark i))=R.localVertex 0 (hingeMark i) :=
  R.actual_hinge_point_fixed i


/-- Projection of the third face spoke onto the normal plane of the
two marked hinge spokes. The coefficients are rational functions of the
actual registered face Gram entries, not independently chosen. -/
def NativeFacet.hingeDet (A : NativeFacet) : ℝ :=
  lor (A.edge 0) (A.edge 0)*lor (A.edge 1) (A.edge 1)-
    (lor (A.edge 0) (A.edge 1))^2

def NativeFacet.rayCoeff0 (A : NativeFacet) : ℝ :=
  (lor (A.edge 1) (A.edge 1)*lor (A.edge 0) (A.edge 2) -
    lor (A.edge 0) (A.edge 1)*lor (A.edge 1) (A.edge 2))/A.hingeDet

def NativeFacet.rayCoeff1 (A : NativeFacet) : ℝ :=
  (lor (A.edge 0) (A.edge 0)*lor (A.edge 1) (A.edge 2) -
    lor (A.edge 0) (A.edge 1)*lor (A.edge 0) (A.edge 2))/A.hingeDet

def NativeFacet.hingeRay (A : NativeFacet) : V4 :=
  A.edge 2 - A.rayCoeff0 • A.edge 0 - A.rayCoeff1 • A.edge 1

theorem transition_spoke (A B : NativeFacet) (i : Fin 3) :
    transition A B *ᵥ A.edge i=B.edge i :=
  transition_column A B i.succ

theorem registered_projected_ray_transports (A B : NativeFacet)
    (h : ∀ i j, A.length i j=B.length i j) :
    transition A B *ᵥ A.hingeRay=B.hingeRay := by
  have H (i j : Fin 3) : lor (A.edge i) (A.edge j)=lor (B.edge i) (B.edge j) := by
    rw [A.edge_dot_from_lengths,B.edge_dot_from_lengths,h,h,h]
  unfold NativeFacet.hingeRay
  simp only [Matrix.mulVec_sub,Matrix.mulVec_smul,transition_spoke]
  unfold NativeFacet.rayCoeff0 NativeFacet.rayCoeff1 NativeFacet.hingeDet
  simp only [H]

def exactBoost (r : ℝ) (x : ℝ×ℝ) : ℝ×ℝ :=
  (Real.cosh r*x.1+Real.sinh r*x.2,Real.sinh r*x.1+Real.cosh r*x.2)

theorem exact_boost_comp (a b : ℝ) (x : ℝ×ℝ) :
    exactBoost b (exactBoost a x)=exactBoost (b+a) x := by
  unfold exactBoost
  apply Prod.ext
  · simp only [Real.cosh_add,Real.sinh_add]
    ring
  · simp only [Real.cosh_add,Real.sinh_add]
    ring

theorem exact_boost_zero (x : ℝ×ℝ) : exactBoost 0 x=x := by
  rcases x with ⟨t,m⟩
  simp [exactBoost]

structure OrientedPlane where
  timeAxis : V4
  spaceAxis : V4
  timeFuture : 0<timeAxis 0
  timeUnit : lor timeAxis timeAxis=-1
  spaceUnit : lor spaceAxis spaceAxis=1
  perp : lor timeAxis spaceAxis=0

def OrientedPlane.put (P : OrientedPlane) (x : ℝ×ℝ) : V4 :=
  x.1 • P.timeAxis+x.2 • P.spaceAxis

def unitT (β : ℝ) : ℝ×ℝ := (Real.cosh β,Real.sinh β)
def unitS (β : ℝ) : ℝ×ℝ := (Real.sinh β,Real.cosh β)

theorem OrientedPlane.put_boost (P : OrientedPlane) (β : ℝ) (x : ℝ×ℝ) :
    P.put (exactBoost β x) = x.1 • P.put (unitT β)+x.2 • P.put (unitS β) := by
  funext i
  simp only [put,exactBoost,unitT,unitS,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- When both charts mark the two actual rays on the registered facet,
the very same native transition has the derived relative boost. In
particular this uses the computed projected ray and the geometric
mapping of the future normal, not an assumed boost map. -/
theorem transition_in_normal_coordinates (A B : NativeFacet) (P Q : OrientedPlane)
    (h : ∀ i j, A.length i j=B.length i j) (a b scale : ℝ) (ne : scale≠0)
    (hnA : A.normal=P.put (unitT a)) (hnB : B.normal=Q.put (unitT b))
    (hrA : A.hingeRay=scale • P.put (unitS a))
    (hrB : B.hingeRay=scale • Q.put (unitS b)) (x : ℝ×ℝ) :
    transition A B *ᵥ P.put x=Q.put (exactBoost (b-a) x) := by
  have hN := transition_future_normal A B
  rw [hnA,hnB] at hN
  have hr := registered_projected_ray_transports A B h
  rw [hrA,hrB,Matrix.mulVec_smul] at hr
  have hR : transition A B *ᵥ P.put (unitS a)=Q.put (unitS b) := by
    funext i
    have hh := congrFun hr i
    simp only [Pi.smul_apply,smul_eq_mul] at hh
    exact mul_left_cancel₀ ne hh
  have allX (z : ℝ×ℝ) :
      transition A B *ᵥ P.put (exactBoost a z)=Q.put (exactBoost b z) := by
    rw [P.put_boost,Q.put_boost,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,hN,hR]
  have H := allX (exactBoost (-a) x)
  rw [exact_boost_comp,exact_boost_comp,add_neg_cancel,exact_boost_zero] at H
  simpa only [sub_eq_add_neg] using H

/-- Explicit measured normal-plane data for the actual three-cell ring.
A scale may be signed: the same registered ray appears in both columns of a
crossing. No equality is requested between incoming and outgoing facet
normals *inside* a cell. That difference is precisely its measured turn. -/
structure MeasuredNorthRing {sq : TentVertex→TentVertex→ℝ} (R : NorthRing sq) where
  plane : Fin 3→OrientedPlane
  betaIn : Fin 3→ℝ
  betaOut : Fin 3→ℝ
  scale : Fin 3→ℝ
  scale_nonzero : ∀ k, scale k≠0
  from_normal : ∀ k, (R.fromFacet k).facet.normal=(plane k).put (unitT (betaOut k))
  into_normal : ∀ k, (R.intoFacet k).facet.normal=(plane (nextNorth k)).put (unitT (betaIn (nextNorth k)))
  from_ray : ∀ k, (R.fromFacet k).facet.hingeRay=
    scale k • (plane k).put (unitS (betaOut k))
  into_ray : ∀ k, (R.intoFacet k).facet.hingeRay=
    scale k • (plane (nextNorth k)).put (unitS (betaIn (nextNorth k)))

def MeasuredNorthRing.defect {R : NorthRing sq} (M : MeasuredNorthRing R) : ℝ :=
  anchoredRapidity (M.betaIn 0) (M.betaOut 0) +
    anchoredRapidity (M.betaIn 1) (M.betaOut 1) +
    anchoredRapidity (M.betaIn 2) (M.betaOut 2)

theorem MeasuredNorthRing.cross_linear {R : NorthRing sq} (M : MeasuredNorthRing R)
    (k : Fin 3) (p : ℝ×ℝ) :
    R.linear k *ᵥ (M.plane k).put p =
      (M.plane (nextNorth k)).put (exactBoost (M.betaIn (nextNorth k)-M.betaOut k) p) := by
  have h i j := ((R.fromFacet k).registered i j).trans
    ((north_circuit_real_length_registration sq k i j).trans ((R.intoFacet k).registered i j).symm)
  exact transition_in_normal_coordinates _ _ _ _ h _ _ _ (M.scale_nonzero k)
    (M.from_normal k) (M.into_normal k) (M.from_ray k) (M.into_ray k) p

theorem transport_difference (A B : NativeFacet) (p v : V4) :
    transport A B (p+v)=transport A B p+transition A B *ᵥ v := by
  have e : p+v-A.points 0=p-A.points 0+v := by abel
  simp only [transport,e,Matrix.mulVec_add,add_assoc]

set_option maxHeartbeats 600000 in
/-- Actual affine ring restricted to its measured oriented normal plane.
The boost is minus the sum of the three signed source turns. The theorem
has no assumption of a flat development or vanishing cycle holonomy. -/
theorem MeasuredNorthRing.actual_holonomy_boost_is_minus_defect {R : NorthRing sq}
    (M : MeasuredNorthRing R) (p : ℝ×ℝ) :
    R.holonomy (R.localVertex 0 .old+(M.plane 0).put p) =
      R.localVertex 0 .old+(M.plane 0).put (exactBoost (-M.defect) p) := by
  have old (k : Fin 3) : R.affine k (R.localVertex k .old)=R.localVertex (nextNorth k) .old := by
    have h : northSharedMark k false (0:Fin 4).castSucc = .old := rfl
    simpa only [h] using (R.actual_crossing k).2.2.1 (0:Fin 4)
  have laws (k : Fin 3) (v : ℝ×ℝ) :
      R.affine k (R.localVertex k .old+(M.plane k).put v)=
        R.localVertex (nextNorth k) .old+(M.plane (nextNorth k)).put
          (exactBoost (M.betaIn (nextNorth k)-M.betaOut k) v) := by
    change transport (R.fromFacet k).facet (R.intoFacet k).facet _=_
    rw [transport_difference]
    change R.affine k (R.localVertex k .old)+R.linear k *ᵥ (M.plane k).put v=_
    rw [old,M.cross_linear]
  have h01 : nextNorth 0=1 := rfl
  have h12 : nextNorth 1=2 := rfl
  have h20 : nextNorth 2=0 := rfl
  unfold NorthRing.holonomy
  rw [laws 0,h01,laws 1,h12,laws 2,h20,exact_boost_comp,exact_boost_comp]
  have eq : M.betaIn 0-M.betaOut 2+(M.betaIn 2-M.betaOut 1)+(M.betaIn 1-M.betaOut 0) =
      -M.defect := by
    unfold MeasuredNorthRing.defect
    simp only [anchored_rapidity_formula]
    ring
  rw [eq]

#print axioms transition_in_normal_coordinates
#print axioms MeasuredNorthRing.actual_holonomy_boost_is_minus_defect

#print axioms north_circuit_actual_incidence
#print axioms NorthRing.actual_crossing
#print axioms actual_north_tent_holonomy_fixes_its_three_marked_vertices
end
end SAQG.Causal.FacetTransport

