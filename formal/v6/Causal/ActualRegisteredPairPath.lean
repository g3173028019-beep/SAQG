import Causal.RegisteredLocalHingeGeometry

/-! Actual measurable conormal readback along independently varied
lengths, with no separate conormal matching postulate for a hinge
once its registration to the four-dimensional cell has been selected. -/
namespace SAQG.Causal.FacetTransport
open Matrix Filter
open scoped Matrix Topology BigOperators
noncomputable section

theorem registered_local_tangent_strict (d : NorthLengthVariation) (h : AllRegisteredHinge)
    (c : Bool×Fin 3) (C : ClosedBranchAt d) (B : ExteriorBranchAt d) :
    0<registeredLocalTangentDet d h c := by
  have H := registered_local_hinge_determinant_matches d h c
  cases h with
  | inl i =>
    have E := actual_closed_area_discriminant d i C.1.1.ne'
    have M : 4*registeredLocalTangentDet d (.inl i) c =
        4*referenceVaried d .old .new*registeredPoleGram d (closedLink i) (closedLink i) := by
      cases i <;> exact H.trans E
    have hp := mul_pos C.1.1 (closed_hinge_denominator_positive d C i)
    rw [mul_assoc] at M
    linarith
  | inr e =>
    have E := actual_exterior_area_discriminant d e
    have M : 4*registeredLocalTangentDet d (.inr e) c=4*registeredExteriorTangentDet d e := H.trans E
    linarith [(B e).1]

theorem registered_local_normal_strict (d : NorthLengthVariation) (h : AllRegisteredHinge)
    (c : Bool×Fin 3) (hc : h∈registeredCellHinges c) (C : ClosedBranchAt d) (B : ExteriorBranchAt d) :
    let u := registeredLocalProjected d h c 0 0
    let v := registeredLocalProjected d h c 1 1
    let g := registeredLocalProjected d h c 0 1
    0<u ∧ 0<v ∧ 0<g^2-u*v := by
  dsimp only
  cases h with
  | inl i =>
    rw [registered_closed_local_projection_is_actual d C,
      registered_closed_local_projection_is_actual d C,registered_closed_local_projection_is_actual d C]
    cases i with
    | inl b => exact (C.2 b).2 c.2
    | inr k => exact (C.1.2 k).2 (decide (c.2=k+1)) (!c.1)
  | inr e =>
    rw [registered_open_local_projection_is_actual,registered_open_local_projection_is_actual,
      registered_open_local_projection_is_actual]
    exact (B e).2 c (Finset.mem_filter.mp hc).2

def registeredULocalPath (d v : NorthLengthVariation) (s : Bool×Fin 3) (h : AllRegisteredHinge) :
    ℝ→ℝ := fun t => registeredLocalProjected (northLine d v t) h s 0 0
def registeredVLocalPath (d v : NorthLengthVariation) (s : Bool×Fin 3) (h : AllRegisteredHinge) :
    ℝ→ℝ := fun t => registeredLocalProjected (northLine d v t) h s 1 1
def registeredCrossLocalPath (d v : NorthLengthVariation) (s : Bool×Fin 3) (h : AllRegisteredHinge) :
    ℝ→ℝ := fun t => registeredLocalProjected (northLine d v t) h s 0 1

theorem geometric_registered_pair_pole_readback (S : Set NorthLengthVariation)
    (ho : IsOpen S) (H : ∀ d∈S, ClosedBranchAt d∧ExteriorBranchAt d) (d : NorthLengthVariation)
    (hd : d∈S) (s : Bool×Fin 3) (h : AllRegisteredHinge) (hc : h∈registeredCellHinges s)
    (π : Equiv.Perm (Fin 5)) (E : ∀ i, registeredHingeFrame h s i=registeredCellFrame s (π i)) :
    ActualConormalPairMatch (registeredCellPoleGramPath d s)
      (registeredULocalPath d northPoleImpulse s h) (registeredVLocalPath d northPoleImpulse s h)
      (registeredCrossLocalPath d northPoleImpulse s h) (π 3) (π 4) 0 := by
  have hn : northLine d northPoleImpulse 0∈S := by simpa only [north_line_zero] using hd
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), northLine d northPoleImpulse t∈S :=
    (north_line_smooth 1 d northPoleImpulse).continuous.continuousAt.eventually (ho.mem_nhds hn)
  filter_upwards [ev] with t ht
  let p := northLine d northPoleImpulse t
  obtain ⟨C,B⟩ := H p ht
  have T := registered_local_tangent_strict p h s C B
  have N := (registered_local_normal_strict p h s hc C B).2.2
  obtain ⟨a,b,c,_⟩ := registered_hinge_conormal_pair_is_actual p s h π E T N
  exact ⟨a,b,c⟩

theorem geometric_registered_pair_volume_readback (d : NorthLengthVariation)
    (C : ClosedBranchAt d) (B : ExteriorBranchAt d) (s : Bool×Fin 3)
    (h : AllRegisteredHinge) (hc : h∈registeredCellHinges s)
    (π : Equiv.Perm (Fin 5)) (E : ∀ i, registeredHingeFrame h s i=registeredCellFrame s (π i)) :
    let u := registeredLocalProjected d h s 0 0
    let v := registeredLocalProjected d h s 1 1
    let g := registeredLocalProjected d h s 0 1
    (-(registeredCellEdgeGram d s).det)=registeredLocalTangentDet d h s*(g^2-u*v) :=
  (registered_hinge_conormal_pair_is_actual d s h π E
    (registered_local_tangent_strict d h s C B) (registered_local_normal_strict d h s hc C B).2.2).2.2.2

#print axioms geometric_registered_pair_pole_readback
#print axioms geometric_registered_pair_volume_readback
end
end SAQG.Causal.FacetTransport
