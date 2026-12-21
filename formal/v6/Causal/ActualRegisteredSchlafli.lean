import Causal.RegisteredPairOrdering
import Causal.RegisteredConormalRegularity

/-! Realizing the Schläfli conormal matches from the actual six registered
simplices. All pair data below are constructed from the same eleven
lengths; the arbitrary numbers are only the fixed exterior reference
anchors. -/
namespace SAQG.Causal.FacetTransport
open Matrix Filter
open scoped Matrix Topology BigOperators
noncomputable section
set_option maxHeartbeats 1600000

def pickedCellHinge (s : Bool×Fin 3) (i j : Fin 5) : AllRegisteredHinge :=
  if q : i≠j then Classical.choose (Finset.card_eq_one.1 (one_registered_hinge_per_off_diagonal_pair s i j q))
  else .inl (.inl false)

theorem picked_cell_hinge_singleton (s : Bool×Fin 3) (i j : Fin 5) (q : i≠j) :
    cellMatchingHinges s i j={pickedCellHinge s i j} := by
  simpa only [pickedCellHinge,dite_eq_left q] using
    (Classical.choose_spec (Finset.card_eq_one.1 (one_registered_hinge_per_off_diagonal_pair s i j q)))

theorem picked_cell_hinge_matches (s : Bool×Fin 3) (i j : Fin 5) (q : i≠j) :
    pickedCellHinge s i j∈cellMatchingHinges s i j := by
  rw [picked_cell_hinge_singleton s i j q]
  exact Finset.mem_singleton_self _

def pickedHingePermutation (s : Bool×Fin 3) (h : AllRegisteredHinge) : Equiv.Perm (Fin 5) :=
  if q : h∈registeredCellHinges s then Classical.choose (actual_registered_hinge_frame_permutation s h q)
  else 1

theorem picked_hinge_permutation_reads (s : Bool×Fin 3) (h : AllRegisteredHinge) (q : h∈registeredCellHinges s) :
    ∀ i, registeredHingeFrame h s i=registeredCellFrame s (pickedHingePermutation s h i) := by
  simpa only [pickedHingePermutation,dite_eq_left q] using
    (Classical.choose_spec (actual_registered_hinge_frame_permutation s h q))

def pickedRayU (d : NorthLengthVariation) (s : Bool×Fin 3) (i j : Fin 5) : ℝ :=
  let h := pickedCellHinge s i j
  if i=pickedHingePermutation s h 3 then registeredLocalProjected d h s 0 0
  else registeredLocalProjected d h s 1 1
def pickedRayV (d : NorthLengthVariation) (s : Bool×Fin 3) (i j : Fin 5) : ℝ :=
  let h := pickedCellHinge s i j
  if i=pickedHingePermutation s h 3 then registeredLocalProjected d h s 1 1
  else registeredLocalProjected d h s 0 0
def pickedRayCross (d : NorthLengthVariation) (s : Bool×Fin 3) (i j : Fin 5) : ℝ :=
  registeredLocalProjected d (pickedCellHinge s i j) s 0 1

theorem actual_picked_pair_matches (S : Set NorthLengthVariation) (ho : IsOpen S)
    (H : ∀ d∈S, ClosedBranchAt d∧ExteriorBranchAt d) (d : NorthLengthVariation) (hd : d∈S)
    (s : Bool×Fin 3) (i j : Fin 5) (q : i≠j) :
    ActualConormalPairMatch (registeredCellPoleGramPath d s)
      (fun t => pickedRayU (northLine d northPoleImpulse t) s i j)
      (fun t => pickedRayV (northLine d northPoleImpulse t) s i j)
      (fun t => pickedRayCross (northLine d northPoleImpulse t) s i j) i j 0 := by
  let h := pickedCellHinge s i j
  let π := pickedHingePermutation s h
  have hm := picked_cell_hinge_matches s i j q
  have hh : h∈registeredCellHinges s := (Finset.mem_filter.mp hm).1
  have E := picked_hinge_permutation_reads s h hh
  have T := geometric_registered_pair_pole_readback S ho H d hd s h hh π E
  have Geq : (fun t => pickedRayCross (northLine d northPoleImpulse t) s i j) =
      registeredCrossLocalPath d northPoleImpulse s h := rfl
  rcases actual_registered_pair_orders s h i j hm π E with ⟨ei,ej⟩ | ⟨ei,ej⟩
  · have eq : i=pickedHingePermutation s (pickedCellHinge s i j) 3 := ei
    have Ueq : (fun t => pickedRayU (northLine d northPoleImpulse t) s i j) =
        registeredULocalPath d northPoleImpulse s h := by
      funext t
      unfold pickedRayU
      dsimp only
      rw [ite_eq_left eq]
      rfl
    have Veq : (fun t => pickedRayV (northLine d northPoleImpulse t) s i j) =
        registeredVLocalPath d northPoleImpulse s h := by
      funext t
      unfold pickedRayV
      dsimp only
      rw [ite_eq_left eq]
      rfl
    rw [Ueq,Veq,Geq]
    have J : ActualConormalPairMatch (registeredCellPoleGramPath d s)
        (registeredULocalPath d northPoleImpulse s h) (registeredVLocalPath d northPoleImpulse s h)
        (registeredCrossLocalPath d northPoleImpulse s h) i j 0 := by
      rw [ei,ej]
      exact T
    exact J
  · have ne : i≠pickedHingePermutation s (pickedCellHinge s i j) 3 := by
      intro e
      exact q (e.trans ej.symm)
    have Ueq : (fun t => pickedRayU (northLine d northPoleImpulse t) s i j) =
        registeredVLocalPath d northPoleImpulse s h := by
      funext t
      unfold pickedRayU
      dsimp only
      rw [ite_eq_right ne]
      rfl
    have Veq : (fun t => pickedRayV (northLine d northPoleImpulse t) s i j) =
        registeredULocalPath d northPoleImpulse s h := by
      funext t
      unfold pickedRayV
      dsimp only
      rw [ite_eq_right ne]
      rfl
    rw [Ueq,Veq,Geq]
    have J : ActualConormalPairMatch (registeredCellPoleGramPath d s)
        (registeredULocalPath d northPoleImpulse s h) (registeredVLocalPath d northPoleImpulse s h)
        (registeredCrossLocalPath d northPoleImpulse s h) j i 0 := by
      rw [ej,ei]
      exact T
    exact actual_pole_pair_match_swap d s _ _ _ j i 0 J

theorem actual_picked_pair_strict (d : NorthLengthVariation) (C : ClosedBranchAt d)
    (B : ExteriorBranchAt d) (s : Bool×Fin 3) (i j : Fin 5) (q : i≠j) :
    0<pickedRayU d s i j ∧ 0<pickedRayV d s i j ∧
      0<(pickedRayCross d s i j)^2-pickedRayU d s i j*pickedRayV d s i j ∧
      0<registeredLocalTangentDet d (pickedCellHinge s i j) s := by
  have hh := (Finset.mem_filter.mp (picked_cell_hinge_matches s i j q)).1
  have ⟨a,b,c⟩ := registered_local_normal_strict d _ s hh C B
  have t := registered_local_tangent_strict d (pickedCellHinge s i j) s C B
  unfold pickedRayU pickedRayV pickedRayCross
  dsimp only
  split
  · exact ⟨a,b,c,t⟩
  · exact ⟨b,a,by simpa only [mul_comm] using c,t⟩

theorem actual_picked_pair_volume (d : NorthLengthVariation) (C : ClosedBranchAt d)
    (B : ExteriorBranchAt d) (s : Bool×Fin 3) (i j : Fin 5) (q : i≠j) :
    -(registeredCellEdgeGram d s).det =
      registeredLocalTangentDet d (pickedCellHinge s i j) s*
        ((pickedRayCross d s i j)^2-pickedRayU d s i j*pickedRayV d s i j) := by
  let h := pickedCellHinge s i j
  have hh := (Finset.mem_filter.mp (picked_cell_hinge_matches s i j q)).1
  have E := picked_hinge_permutation_reads s h hh
  have V := geometric_registered_pair_volume_readback d C B s h hh _ E
  unfold pickedRayU pickedRayV pickedRayCross
  dsimp only
  split
  · exact V
  · simpa only [mul_comm] using V

theorem actual_picked_angle_is_registered (d : NorthLengthVariation) (C : ClosedBranchAt d)
    (s : Bool×Fin 3) (i j : Fin 5) :
    canonicalGramTurn (pickedRayU d s i j) (pickedRayV d s i j) (pickedRayCross d s i j) =
      allRegisteredAngle d (pickedCellHinge s i j) s := by
  unfold pickedRayU pickedRayV pickedRayCross
  dsimp only
  split
  · exact registered_local_angle_is_actual d C _ s
  · exact (canonical_gram_turn_swap_rays _ _ _).trans (registered_local_angle_is_actual d C _ s)

theorem actual_registered_projection_smooth (n : WithTop ℕ∞) (S : Set NorthLengthVariation)
    (ho : IsOpen S) (H : ∀ d∈S, ClosedBranchAt d∧ExteriorBranchAt d) (d : NorthLengthVariation)
    (hd : d∈S) (s : Bool×Fin 3) (h : AllRegisteredHinge) (i j : Fin 2) :
    ContDiffAt ℝ n (fun q => registeredLocalProjected q h s i j) d := by
  obtain ⟨C,B⟩ := H d hd
  have ev : ∀ᶠ q in 𝓝 d, q∈S := ho.mem_nhds hd
  cases h with
  | inl h =>
    let r : Fin 2→Link := match h with
      | .inl _ => ![polarIn s.2,polarOut s.2]
      | .inr k => ![otherEquator k (decide (s.2=k+1)),starPole (!s.1)]
    have D := registered_star_gram_smooth n d C.1.1.ne' _
      (closed_hinge_denominator_positive d C h).ne' (r i) (r j)
    refine D.congr_of_eventuallyEq ?_
    filter_upwards [ev] with q hq
    exact registered_closed_local_projection_is_actual q (H q hq).1 h s i j
  | inr e =>
    let r : Fin 2→TentVertex := ![e.ray0,e.ray1 s]
    have D := actual_exterior_projected_gram_smooth n d e (B e).1.ne' (r i) (r j)
    exact D.congr_of_eventuallyEq (Eventually.of_forall (fun q =>
      registered_open_local_projection_is_actual q e s i j))

theorem actual_picked_u_smooth (n : WithTop ℕ∞) (S : Set NorthLengthVariation)
    (ho : IsOpen S) (H : ∀ d∈S, ClosedBranchAt d∧ExteriorBranchAt d) (d : NorthLengthVariation)
    (hd : d∈S) (s : Bool×Fin 3) (i j : Fin 5) :
    ContDiffAt ℝ n (fun q => pickedRayU q s i j) d := by
  by_cases e : i=pickedHingePermutation s (pickedCellHinge s i j) 3
  · refine (actual_registered_projection_smooth n S ho H d hd s (pickedCellHinge s i j) 0 0).congr_of_eventuallyEq ?_
    apply Eventually.of_forall
    intro x
    unfold pickedRayU
    dsimp only
    rw [ite_eq_left e]
  · refine (actual_registered_projection_smooth n S ho H d hd s (pickedCellHinge s i j) 1 1).congr_of_eventuallyEq ?_
    apply Eventually.of_forall
    intro x
    unfold pickedRayU
    dsimp only
    rw [ite_eq_right e]

theorem actual_picked_v_smooth (n : WithTop ℕ∞) (S : Set NorthLengthVariation)
    (ho : IsOpen S) (H : ∀ d∈S, ClosedBranchAt d∧ExteriorBranchAt d) (d : NorthLengthVariation)
    (hd : d∈S) (s : Bool×Fin 3) (i j : Fin 5) :
    ContDiffAt ℝ n (fun q => pickedRayV q s i j) d := by
  by_cases e : i=pickedHingePermutation s (pickedCellHinge s i j) 3
  · refine (actual_registered_projection_smooth n S ho H d hd s (pickedCellHinge s i j) 1 1).congr_of_eventuallyEq ?_
    apply Eventually.of_forall
    intro x
    unfold pickedRayV
    dsimp only
    rw [ite_eq_left e]
  · refine (actual_registered_projection_smooth n S ho H d hd s (pickedCellHinge s i j) 0 0).congr_of_eventuallyEq ?_
    apply Eventually.of_forall
    intro x
    unfold pickedRayV
    dsimp only
    rw [ite_eq_right e]

def buildActualRegisteredCellWitness (S : Set NorthLengthVariation) (ho : IsOpen S)
    (H : ∀ d∈S, ClosedBranchAt d∧ExteriorBranchAt d) (d : NorthLengthVariation) (hd : d∈S)
    (s : Bool×Fin 3) : RegisteredCellConormalWitness d s := by
  obtain ⟨C,B⟩ := H d hd
  have Det : (registeredCellEdgeGram d s).det≠0 := by
    have R := actual_picked_pair_volume d C B s 0 1 (by decide)
    obtain ⟨_,_,g,a⟩ := actual_picked_pair_strict d C B s 0 1 (by decide)
    exact neg_ne_zero.mp (by rw [R]; exact (mul_pos a g).ne')
  refine
    { dM := fun i j => lengthDirectional (fun q => barycentricConormalGram
        (registeredCellEdgeGram q s) i j) d northPoleImpulse
      timelike := ?_
      conormal_gram_differentiable := actual_registered_cell_conormal_pole_velocity d s Det
      localMetrics := ?_
      areas := ?_
      angles := ?_ }
  · intro i
    let j : Fin 5 := if i=0 then 1 else 0
    have qi : i≠j := by
      by_cases h : i=0
      · simp [j,h]
      · simp [j,h]
    have M := (actual_picked_pair_matches S ho H d hd s i j qi).self_of_nhds
    obtain ⟨_,v,g,_⟩ := actual_picked_pair_strict d C B s i j qi
    rw [M.1]
    simp only [north_line_zero]
    exact neg_lt_zero.mpr (div_pos v g)
  · refine
      { u := fun i j t => pickedRayU (northLine d northPoleImpulse t) s i j
        v := fun i j t => pickedRayV (northLine d northPoleImpulse t) s i j
        g := fun i j t => pickedRayCross (northLine d northPoleImpulse t) s i j
        du := fun i j => lengthDirectional (fun q => pickedRayU q s i j) d northPoleImpulse
        dv := fun i j => lengthDirectional (fun q => pickedRayV q s i j) d northPoleImpulse
        dg := fun i j => lengthDirectional (fun q => pickedRayCross q s i j) d northPoleImpulse
        tangentDet := fun i j => registeredLocalTangentDet d (pickedCellHinge s i j) s
        meters := actual_picked_pair_matches S ho H d hd s
        volumes := ?_
        strict := ?_
        derivs := ?_ }
    · intro i j q
      simpa only [registeredCellPoleGramPath,north_line_zero] using actual_picked_pair_volume d C B s i j q
    · intro i j q
      simpa only [north_line_zero] using actual_picked_pair_strict d C B s i j q
    · intro i j _
      have D₁ := (actual_picked_u_smooth 1 S ho H d hd s i j).differentiableAt (by norm_num)
      have D₂ := (actual_picked_v_smooth 1 S ho H d hd s i j).differentiableAt (by norm_num)
      have D₃ := (actual_registered_projection_smooth 1 S ho H d hd s
        (pickedCellHinge s i j) 0 1).differentiableAt (by norm_num)
      exact ⟨actual_length_directional_derivative _ _ _ D₁,
        actual_length_directional_derivative _ _ _ D₂,actual_length_directional_derivative _ _ _ D₃⟩
  · intro i j h hm
    have q := (Finset.mem_filter.mp hm).2.1
    rw [picked_cell_hinge_singleton s i j q] at hm
    have e := Finset.mem_singleton.1 hm
    rw [e]
    exact registered_local_hinge_area_is_geometric d _ _
      (registered_local_tangent_strict d _ s C B).le
  · intro i j h hm
    have q := (Finset.mem_filter.mp hm).2.1
    rw [picked_cell_hinge_singleton s i j q] at hm
    have e := Finset.mem_singleton.1 hm
    rw [e]
    have hn : northLine d northPoleImpulse 0∈S := by simpa only [north_line_zero] using hd
    have ev : ∀ᶠ t in 𝓝 (0:ℝ), northLine d northPoleImpulse t∈S :=
      (north_line_smooth 1 d northPoleImpulse).continuous.continuousAt.eventually (ho.mem_nhds hn)
    filter_upwards [ev] with t ht
    exact actual_picked_angle_is_registered _ (H _ ht).1 s i j

/-- Each one of the six actual cells has exactly zero signed pole
angular work on the verified common open branch. -/
theorem actual_registered_cell_pole_schlafli
    (S : Set NorthLengthVariation) (ho : IsOpen S)
    (H : ∀ d∈S, ClosedBranchAt d∧ExteriorBranchAt d)
    (d : NorthLengthVariation) (hd : d∈S) (s : Bool×Fin 3) :
    actualCellPoleAngularWork d s=0 :=
  actual_cell_schlafli_of_registered_conormals d s (buildActualRegisteredCellWitness S ho H d hd s)

/-- The explicit angular residual of the actual anchored reference action
vanishes on a whole independent-length neighborhood, for each fixed anchor. -/
theorem actual_registered_schlafli_neighborhood (charge : ℝ) (anchor : RegisteredOpenHinge→ℝ) :
    ∀ᶠ d : NorthLengthVariation in 𝓝 0,
      fullPoleAngularResidual charge (registeredExteriorAction charge anchor) d=0 := by
  obtain ⟨S,ho,h0,hS⟩ := actual_open_and_interior_common_neighborhood
  have E : ∀ᶠ d in 𝓝 (0:NorthLengthVariation), d∈S := ho.mem_nhds h0
  filter_upwards [E] with d hd
  obtain ⟨C,B⟩ := hS d hd
  exact real_full_angular_residual_zero_of_registered_conormals charge anchor d C B
    (fun s => ⟨buildActualRegisteredCellWitness S ho hS d hd s⟩)

/-- Source pole equation on the actual independently varying neighborhood:
only the five area-rate times defect terms remain. -/
theorem actual_anchored_pole_equation_neighborhood (charge : ℝ)
    (anchor : RegisteredOpenHinge→ℝ) :
    ∀ᶠ d : NorthLengthVariation in 𝓝 0,
      fullPoleGradientWithExterior charge (registeredExteriorAction charge anchor) d=closedPoleWork charge d := by
  obtain ⟨S,ho,h0,hS⟩ := actual_open_and_interior_common_neighborhood
  have E : ∀ᶠ d in 𝓝 (0:NorthLengthVariation), d∈S := ho.mem_nhds h0
  filter_upwards [E,actual_registered_schlafli_neighborhood charge anchor] with d hd hz
  obtain ⟨C,B⟩ := hS d hd
  have J := actual_pole_response_with_exterior charge (registeredExteriorAction charge anchor) d C
    ((actual_exterior_action_smooth 1 d B charge anchor).differentiableAt (by norm_num))
  change fullPoleGradientWithExterior charge (registeredExteriorAction charge anchor) d =
    closedPoleWork charge d+fullPoleAngularResidual charge (registeredExteriorAction charge anchor) d at J
  simpa only [hz,add_zero] using J

theorem actual_anchored_reference_pole_stationary (charge : ℝ)
    (anchor : RegisteredOpenHinge→ℝ) :
    fullPoleGradientWithExterior charge (registeredExteriorAction charge anchor) 0=0 := by
  rw [(actual_anchored_pole_equation_neighborhood charge anchor).self_of_nhds]
  simp only [closedPoleWork,actual_closed_defects_reference_zero,mul_zero,Finset.sum_const_zero]

/-- Exact pole row of the *same actual* five-interior/24-exterior
length action at the verified nonsymmetric developed reference. -/
theorem actual_anchored_reference_pole_hessian (charge : ℝ) (anchor : RegisteredOpenHinge→ℝ)
    (v : NorthLengthVariation) :
    lengthDirectional (fullPoleGradientWithExterior charge (registeredExteriorAction charge anchor)) 0 v =
      closedReferencePoleRow charge v := by
  obtain ⟨S,ho,h0,hS⟩ := actual_open_and_interior_common_neighborhood
  have E : ∀ᶠ d in 𝓝 (0:NorthLengthVariation), d∈S := ho.mem_nhds h0
  exact real_anchored_reference_pole_hessian_of_registered_conormals charge anchor v
    (E.mono (fun d hd s => ⟨buildActualRegisteredCellWitness S ho hS d hd s⟩))

#print axioms buildActualRegisteredCellWitness
#print axioms actual_registered_schlafli_neighborhood
#print axioms actual_anchored_pole_equation_neighborhood
#print axioms actual_anchored_reference_pole_stationary
#print axioms actual_anchored_reference_pole_hessian
end
end SAQG.Causal.FacetTransport
