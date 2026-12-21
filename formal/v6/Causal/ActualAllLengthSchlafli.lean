import Causal.ActualAllHeightReducedQuadratic

/-! The same actual six registered conormal geometries have zero
Schläfli angular work in EVERY independent length direction, not just
the pole direction. Here the already checked pointwise conormal/ray
readback is applied along the arbitrary affine length path. -/
namespace SAQG.Causal.FacetTransport
open Matrix Filter
open scoped Matrix Topology BigOperators
noncomputable section
set_option maxHeartbeats 800000

def actualAngleDirection (d v : NorthLengthVariation) (h : AllRegisteredHinge) (s : Bool×Fin 3) : ℝ :=
  deriv (fun t => allRegisteredAngle (northLine d v t) h s) 0

theorem actual_all_length_cell_schlafli
    (S : Set NorthLengthVariation) (ho : IsOpen S)
    (H : ∀ d∈S, ClosedBranchAt d∧ExteriorBranchAt d)
    (d v : NorthLengthVariation) (hd : d∈S) (s : Bool×Fin 3) :
    (∑ h ∈ registeredCellHinges s, allRegisteredArea d h*actualAngleDirection d v h s)=0 := by
  obtain ⟨C,B⟩ := H d hd
  let path := fun t => registeredCellEdgeGram (northLine d v t) s
  have hz : northLine d v 0∈S := by simpa only [north_line_zero] using hd
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), northLine d v t∈S :=
    (north_line_smooth 1 d v).continuous.continuousAt.eventually (ho.mem_nhds hz)
  have Det : (registeredCellEdgeGram d s).det≠0 := by
    have R := actual_picked_pair_volume d C B s 0 1 (by decide)
    obtain ⟨_,_,g,a⟩ := actual_picked_pair_strict d C B s 0 1 (by decide)
    exact neg_ne_zero.mp (by rw [R]; exact (mul_pos a g).ne')
  let dM i j := lengthDirectional (fun p => barycentricConormalGram (registeredCellEdgeGram p s) i j) d v
  let rdU i j t := pickedRayU (northLine d v t) s i j
  let rdV i j t := pickedRayV (northLine d v t) s i j
  let rdG i j t := pickedRayCross (northLine d v t) s i j
  let m : MeasuredCellAnglePath path 0 :=
    { u := rdU
      v := rdV
      g := rdG
      du := fun i j => lengthDirectional (fun q => pickedRayU q s i j) d v
      dv := fun i j => lengthDirectional (fun q => pickedRayV q s i j) d v
      dg := fun i j => lengthDirectional (fun q => pickedRayCross q s i j) d v
      tangentDet := fun i j => registeredLocalTangentDet d (pickedCellHinge s i j) s
      meters := by
        intro i j h
        filter_upwards [ev] with t ht
        have M := (actual_picked_pair_matches S ho H (northLine d v t) ht s i j h).self_of_nhds
        simpa only [rdU,rdV,rdG,path,registeredCellPoleGramPath,north_line_zero] using M
      volumes := by
        intro i j h
        simpa only [path,rdU,rdV,rdG,north_line_zero] using actual_picked_pair_volume d C B s i j h
      strict := by
        intro i j h
        simpa only [rdU,rdV,rdG,north_line_zero] using actual_picked_pair_strict d C B s i j h
      derivs := by
        intro i j _
        have D₁ := (actual_picked_u_smooth 1 S ho H d hd s i j).differentiableAt (by norm_num)
        have D₂ := (actual_picked_v_smooth 1 S ho H d hd s i j).differentiableAt (by norm_num)
        have D₃ := (actual_registered_projection_smooth 1 S ho H d hd s
          (pickedCellHinge s i j) 0 1).differentiableAt (by norm_num)
        exact ⟨actual_length_directional_derivative _ _ _ D₁,
          actual_length_directional_derivative _ _ _ D₂,actual_length_directional_derivative _ _ _ D₃⟩ }
  have TM (i : Fin 5) : barycentricConormalGram (path 0) i i<0 := by
    simpa only [path,registeredCellPoleGramPath,north_line_zero] using
      (buildActualRegisteredCellWitness S ho H d hd s).timelike i
  have CM (i j : Fin 5) : HasDerivAt (fun t => barycentricConormalGram (path t) i j) (dM i j) 0 :=
    actual_length_directional_derivative _ _ _
      ((actual_registered_cell_conormal_smooth 1 d s Det i j).differentiableAt (by norm_num))
  have E (i j : Fin 5) : m.work i j =
      ∑ h∈cellMatchingHinges s i j, allRegisteredArea d h*actualAngleDirection d v h s := by
    by_cases q : i=j
    · subst j
      simp [MeasuredCellAnglePath.work,cellMatchingHinges,CellPairMatches]
    · rw [picked_cell_hinge_singleton s i j q,Finset.sum_singleton,MeasuredCellAnglePath.work,ite_eq_right q]
      have nr := registered_local_tangent_strict d (pickedCellHinge s i j) s C B
      have nA := registered_local_hinge_area_is_geometric d (pickedCellHinge s i j) s nr.le
      change √(registeredLocalTangentDet d (pickedCellHinge s i j) s)/2* _=_
      rw [nA]
      apply congrArg (allRegisteredArea d (pickedCellHinge s i j)*·)
      have I : (fun t => canonicalGramTurn (rdU i j t) (rdV i j t) (rdG i j t))
          =ᶠ[𝓝 0] (fun t => allRegisteredAngle (northLine d v t) (pickedCellHinge s i j) s) := by
        filter_upwards [ev] with t ht
        exact actual_picked_angle_is_registered _ (H _ ht).1 s i j
      exact I.deriv_eq
  have K := measured_cell_schlafli path dM 0 TM CM m
  simp_rw [E] at K
  rw [cell_pair_double_count_registered s] at K
  exact (mul_eq_zero.mp K).resolve_left (by norm_num)

theorem actual_all_length_schlafli_regroup
    (S : Set NorthLengthVariation) (ho : IsOpen S)
    (H : ∀ d∈S, ClosedBranchAt d∧ExteriorBranchAt d)
    (d v : NorthLengthVariation) (hd : d∈S) :
    (∑ h : AllRegisteredHinge, allRegisteredArea d h*
      ∑ s∈hingeCells (allRegisteredHinge h), actualAngleDirection d v h s)=0 := by

  have E : (∑ h : AllRegisteredHinge, allRegisteredArea d h*
      ∑ s∈hingeCells (allRegisteredHinge h), actualAngleDirection d v h s)=
      ∑ s : Bool×Fin 3, ∑ h∈registeredCellHinges s, allRegisteredArea d h*actualAngleDirection d v h s := by
    unfold registeredCellHinges
    simp only [Finset.mul_sum,Finset.sum_filter]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_mem,Finset.univ_inter]
  rw [E]
  simp only [actual_all_length_cell_schlafli S ho H d v hd,Finset.sum_const_zero]

def actualAnchoredHingeAngle (a : RegisteredOpenHinge→ℝ) (d : NorthLengthVariation) :
    AllRegisteredHinge→ℝ
  | .inl i => closedDefect d i
  | .inr h => registeredExteriorTurn a d h

private theorem actual_anchored_hinge_registers_turn_sum
    (a : RegisteredOpenHinge→ℝ) (d : NorthLengthVariation) (h : AllRegisteredHinge) :
    actualAnchoredHingeAngle a d h=(match h with
      | .inl _ => 0
      | .inr e => a e) + ∑ s∈hingeCells (allRegisteredHinge h), allRegisteredAngle d h s := by
  cases h with
  | inl i => exact (closed_angle_is_incident_cell_sum d i).trans (zero_add _).symm
  | inr e => rfl

private theorem actual_all_length_incident_angle_derivative
    (S : Set NorthLengthVariation) (ho : IsOpen S)
    (H : ∀ d∈S, ClosedBranchAt d∧ExteriorBranchAt d)
    (d v : NorthLengthVariation) (hd : d∈S) (h : AllRegisteredHinge)
    (s : Bool×Fin 3) (hs : s∈hingeCells (allRegisteredHinge h)) :
    HasDerivAt (fun t => allRegisteredAngle (northLine d v t) h s) (actualAngleDirection d v h s) 0 := by
  let U (t : ℝ) := registeredLocalProjected (northLine d v t) h s 0 0
  let V (t : ℝ) := registeredLocalProjected (northLine d v t) h s 1 1
  let G (t : ℝ) := registeredLocalProjected (northLine d v t) h s 0 1
  have e (i j : Fin 2) := actual_length_directional_derivative
    (fun d => registeredLocalProjected d h s i j) d v
    ((actual_registered_projection_smooth 1 S ho H d hd s h i j).differentiableAt (by norm_num))
  obtain ⟨C,B⟩ := H d hd
  have mem : h∈registeredCellHinges s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩
  obtain ⟨u,w,g⟩ := registered_local_normal_strict d h s mem C B
  have du : 0<U 0 := by simpa only [U,north_line_zero] using u
  have dv : 0<V 0 := by simpa only [V,north_line_zero] using w
  have dg : 0<(G 0)^2-U 0*V 0 := by simpa only [U,V,G,north_line_zero] using g
  have J := canonical_gram_turn_derivative du dv dg (e 0 0) (e 1 1) (e 0 1)
  have hz : northLine d v 0∈S := by simpa only [north_line_zero] using hd
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), northLine d v t∈S :=
    (north_line_smooth 1 d v).continuous.continuousAt.eventually (ho.mem_nhds hz)
  have L : (fun t => allRegisteredAngle (northLine d v t) h s)=ᶠ[𝓝 0]
      (fun t => canonicalGramTurn (U t) (V t) (G t)) := by
    filter_upwards [ev] with t ht
    exact (registered_local_angle_is_actual _ (H _ ht).1 h s).symm
  have F := J.congr_of_eventuallyEq L
  unfold actualAngleDirection
  rwa [F.deriv]

theorem actual_all_length_anchored_angle_jet
    (S : Set NorthLengthVariation) (ho : IsOpen S)
    (H : ∀ d∈S, ClosedBranchAt d∧ExteriorBranchAt d)
    (d v : NorthLengthVariation) (hd : d∈S) (a : RegisteredOpenHinge→ℝ) (h : AllRegisteredHinge) :
    HasDerivAt (fun t => actualAnchoredHingeAngle a (northLine d v t) h)
      (∑ s∈hingeCells (allRegisteredHinge h), actualAngleDirection d v h s) 0 := by
  have J := HasDerivAt.fun_sum (u:=hingeCells (allRegisteredHinge h))
    (fun s hs => actual_all_length_incident_angle_derivative S ho H d v hd h s hs)
  let A := match h with | .inl _ => 0 | .inr e => a e
  exact (J.const_add A).congr_of_eventuallyEq (Eventually.of_forall
    (fun t => actual_anchored_hinge_registers_turn_sum a (northLine d v t) h))

theorem actual_registered_action_all_length_area_row
    (S : Set NorthLengthVariation) (ho : IsOpen S)
    (H : ∀ d∈S, ClosedBranchAt d∧ExteriorBranchAt d)
    (d v : NorthLengthVariation) (hd : d∈S) (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    lengthDirectional (actualRegisteredTotal c a) d v =
      c*∑ h : AllRegisteredHinge, lengthDirectional (fun q => allRegisteredArea q h) d v*
         actualAnchoredHingeAngle a d h := by
  obtain ⟨C,B⟩ := H d hd
  have D (h : AllRegisteredHinge) : HasDerivAt (fun t => allRegisteredArea (northLine d v t) h)
      (lengthDirectional (fun q => allRegisteredArea q h) d v) 0 := by
    cases h with
    | inl i =>
      exact actual_length_directional_derivative (fun q => closedArea q i) d v
        ((actual_closed_area_smooth 1 d C i).differentiableAt (by norm_num))
    | inr e =>
      exact actual_length_directional_derivative (fun q => registeredExteriorArea q e) d v
        ((actual_exterior_area_smooth 1 d e (B e).1).differentiableAt (by norm_num))
  have J := (HasDerivAt.fun_sum (u:=Finset.univ)
    (fun (h : AllRegisteredHinge) _ => (D h).mul
      (actual_all_length_anchored_angle_jet S ho H d v hd a h))).const_mul c
  have R : (fun t => actualRegisteredTotal c a (northLine d v t)) =
      (fun t => c*∑ h : AllRegisteredHinge, allRegisteredArea (northLine d v t) h*
        actualAnchoredHingeAngle a (northLine d v t) h) := by
    funext t
    let p := northLine d v t
    have E := (Fintype.sum_sum_type
      (fun h : AllRegisteredHinge => allRegisteredArea p h*actualAnchoredHingeAngle a p h)).symm
    simp only [allRegisteredArea,actualAnchoredHingeAngle] at E
    unfold actualRegisteredTotal closedAction registeredExteriorAction
    rw [← mul_add]
    exact congrArg (c*·) E
  simp only [north_line_zero,Finset.sum_add_distrib] at J
  rw [actual_all_length_schlafli_regroup S ho H d v hd,add_zero] at J
  have K := actual_length_directional_derivative (actualRegisteredTotal c a) d v
    ((actual_registered_total_smooth 1 d C B c a).differentiableAt (by norm_num))
  rw [R] at K
  exact K.unique J

#print axioms actual_all_length_cell_schlafli
#print axioms actual_all_length_schlafli_regroup
#print axioms actual_registered_action_all_length_area_row
end
end SAQG.Causal.FacetTransport
