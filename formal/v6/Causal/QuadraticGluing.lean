import Causal.Fresnel
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic
/-! §12.4: the endpoint phase argument in a finite-dimensional quadratic
model with four freely specifiable tip displacements and one Q. -/
namespace SAQG.Causal
open Matrix
open scoped BigOperators
noncomputable section

abbrev CutCoordinates := Fin 5 → ℝ
def gauge (v : CutCoordinates) : Prop := v 4 = 0

def coordinateImpulse (j : Fin 5) : CutCoordinates := fun i => if i=j then 1 else 0

structure EndpointQuadratic where
  incoming : Matrix (Fin 5) (Fin 5) ℝ
  outgoing : Matrix (Fin 5) (Fin 5) ℝ
  mixed : Matrix (Fin 5) (Fin 5) ℝ
  incoming_sym : incoming.transpose = incoming
  outgoing_sym : outgoing.transpose = outgoing

def rightGradient (A : EndpointQuadratic) (x y : CutCoordinates) : CutCoordinates :=
  A.outgoing.mulVec y + A.mixed.transpose.mulVec x

def leftGradient (A : EndpointQuadratic) (x y : CutCoordinates) : CutCoordinates :=
  A.incoming.mulVec x + A.mixed.mulVec y

def middleStationary (L R : EndpointQuadratic) (x y z : CutCoordinates) : Prop :=
  rightGradient L x y + leftGradient R y z = 0

/-- A solution at constant Q is unchanged as a stationary solution by
independently moving either outer tip. Comparing with the zero solution
gives the left and right contractions that must vanish on gauge columns. -/
theorem flat_tips_force_neighbor_decoupling (L R : EndpointQuadratic)
    (flat : ∀ x y z : CutCoordinates, x 4=y 4 → y 4=z 4 → middleStationary L R x y z) :
    (∀ v, gauge v → L.mixed.transpose.mulVec v=0) ∧
    (∀ v, gauge v → R.mixed.mulVec v=0) := by
  constructor
  · intro v hv
    simpa [middleStationary,rightGradient,leftGradient] using (flat v 0 0 hv rfl)
  · intro v hv
    simpa [middleStationary,rightGradient,leftGradient] using (flat 0 0 v rfl hv.symm)

private theorem matrix_impulse (A : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    (A.mulVec (coordinateImpulse j)) i=A i j := by
  classical
  simp [Matrix.mulVec,dotProduct,coordinateImpulse, mul_ite]

/-- Any step admitting an independently variable flat test on each side has
exactly its Q-Q block in the mixed Hessian. Thus phase dressing is not
predicated on dropping mixed gauge entries by a gauge choice. -/
theorem mixed_is_physical_only (P A N : EndpointQuadratic)
    (before : ∀ x y z : CutCoordinates, x 4=y 4 → y 4=z 4 → middleStationary P A x y z)
    (after : ∀ x y z : CutCoordinates, x 4=y 4 → y 4=z 4 → middleStationary A N x y z) :
    ∀ i j, A.mixed i j = if i=4 ∧ j=4 then A.mixed 4 4 else 0 := by
  intro i j
  by_cases hi : i=4
  · by_cases hj : j=4
    · simp [hi,hj]
    · have h := (flat_tips_force_neighbor_decoupling P A before).2
        (coordinateImpulse j) (by simp [gauge,coordinateImpulse,Ne.symm hj])
      have e := congrFun h i
      simpa [hi,hj,matrix_impulse] using e
  · have h := (flat_tips_force_neighbor_decoupling A N after).1
      (coordinateImpulse i) (by simp [gauge,coordinateImpulse,Ne.symm hi])
    have e := congrFun h j
    simpa [hi,matrix_impulse] using e

def bilinearCut (H : Matrix (Fin 5) (Fin 5) ℝ) (x y : CutCoordinates) : ℝ :=
  ∑ i, ∑ j, x i*H i j*y j

theorem physical_bilinear (H : Matrix (Fin 5) (Fin 5) ℝ) (x y : CutCoordinates)
    (rankOne : ∀ i j, H i j=if i=4 ∧ j=4 then H 4 4 else 0) :
    bilinearCut H x y = x 4*H 4 4*y 4 := by
  unfold bilinearCut
  have R (i j : Fin 5) : x i*H i j*y j = if i=4 ∧ j=4 then x 4*H 4 4*y 4 else 0 := by
    conv_lhs => rw [rankOne i j]
    by_cases h : i=4 ∧ j=4
    · obtain ⟨rfl,rfl⟩ := h
      simp
    · simp [h]
  calc
    _ = ∑ i : Fin 5, ∑ j : Fin 5, if i=4 ∧ j=4 then x 4*H 4 4*y 4 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact R i j
    _ = _ := by
      simp [ite_and]

def stepQuadratic (A : EndpointQuadratic) (x y : CutCoordinates) : ℝ :=
  bilinearCut A.incoming x x/2 + bilinearCut A.outgoing y y/2 + bilinearCut A.mixed x y

def incomingPhase (A : EndpointQuadratic) (x : CutCoordinates) : ℝ :=
  (bilinearCut A.incoming x x + A.mixed 4 4*(x 4)^2)/2

def outgoingPhase (A : EndpointQuadratic) (y : CutCoordinates) : ℝ :=
  (bilinearCut A.outgoing y y + A.mixed 4 4*(y 4)^2)/2

/-- The actual stationary action separates into the two end phases and the
physical free quadratic form. An interval is physical when κ=-1/τ. -/
theorem separates_into_endpoint_phases (A : EndpointQuadratic) (x y : CutCoordinates)
    (rankOne : ∀ i j, A.mixed i j=if i=4 ∧ j=4 then A.mixed 4 4 else 0) :
    stepQuadratic A x y = incomingPhase A x+outgoingPhase A y
      - A.mixed 4 4*(y 4-x 4)^2/2 := by
  unfold stepQuadratic incomingPhase outgoingPhase
  rw [physical_bilinear A.mixed x y rankOne]
  ring

/-- The phases on an inserted middle cut cancel for any coordinates.
Testing all three identical coordinates is enough, after the two mixed
blocks have already been derived to be purely Q-Q. -/
theorem phase_cancels_at_insertion (L R : EndpointQuadratic) (q : CutCoordinates)
    (leftPhysical : ∀ i j, L.mixed i j=if i=4 ∧ j=4 then L.mixed 4 4 else 0)
    (rightPhysical : ∀ i j, R.mixed i j=if i=4 ∧ j=4 then R.mixed 4 4 else 0)
    (flat : middleStationary L R q q q) :
    outgoingPhase L q+incomingPhase R q=0 := by
  have hs : ∀ i, (L.outgoing.mulVec q) i+(L.mixed.transpose.mulVec q) i+
      ((R.incoming.mulVec q) i+(R.mixed.mulVec q) i)=0 := by
    intro i
    exact congrFun flat i
  have sumZero : (∑ i, q i*((L.outgoing.mulVec q) i+(L.mixed.transpose.mulVec q) i+
      ((R.incoming.mulVec q) i+(R.mixed.mulVec q) i)))=0 := by simp [hs]
  simp only [mul_add, Finset.sum_add_distrib] at sumZero
  have hm (H : Matrix (Fin 5) (Fin 5) ℝ) :
      (∑ i, q i*(H.mulVec q) i)=bilinearCut H q q := by
    simp [bilinearCut, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have lt : ∀ i j, L.mixed.transpose i j=if i=4 ∧ j=4 then L.mixed.transpose 4 4 else 0 := by
    intro i j
    simpa [and_comm] using leftPhysical j i
  simp only [hm, physical_bilinear L.mixed.transpose q q lt,
    physical_bilinear R.mixed q q rightPhysical, Matrix.transpose_apply] at sumZero
  unfold outgoingPhase incomingPhase
  linarith

#print axioms mixed_is_physical_only
#print axioms separates_into_endpoint_phases
#print axioms phase_cancels_at_insertion
end
end SAQG.Causal
