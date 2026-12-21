import Causal.RegisteredExteriorRegularity

/-! Regroup the actual angular residual of the finite action by its six
simplices. No residual is assumed to cancel. The exterior area factors
do not depend on the pole direction, and the fixed endpoint anchors drop
from this angular work exactly. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology BigOperators
noncomputable section

def closedCellAngle (d : NorthLengthVariation) :
    ClosedHingeIndex→(Bool×Fin 3)→ℝ
  | .inl b, s => polarTurn d b s.2
  | .inr h, s => eqTurn d h (decide (s.2=h+1)) (!s.1)

theorem closed_angle_is_incident_cell_sum (d : NorthLengthVariation) (i : ClosedHingeIndex) :
    closedDefect d i = ∑ s ∈ hingeCells (.pole (closedLink i)), closedCellAngle d i s := by
  cases i with
  | inl b =>
    have E : hingeCells (.pole (closedLink (.inl b))) = {(!b,0),(!b,1),(!b,2)} := by
      revert b
      decide
    rw [E]
    cases b <;> simp [closedDefect,polarDefect,closedCellAngle] <;> ring
  | inr h =>
    have E : hingeCells (.pole (closedLink (.inr h))) =
        {(true,h+1),(true,h+2),(false,h+1),(false,h+2)} := by
      revert h
      decide
    rw [E]
    fin_cases h <;> norm_num [closedDefect,eqDefect,closedCellAngle] <;> ring

def allRegisteredArea (d : NorthLengthVariation) : AllRegisteredHinge→ℝ
  | .inl i => closedArea d i
  | .inr h => registeredExteriorArea d h

def allRegisteredAngle (d : NorthLengthVariation) : AllRegisteredHinge→(Bool×Fin 3)→ℝ
  | .inl i => closedCellAngle d i
  | .inr h => registeredExteriorLocalTurn d h

def allRegisteredAnglePole (d : NorthLengthVariation) (h : AllRegisteredHinge) (s : Bool×Fin 3) : ℝ :=
  deriv (fun t => allRegisteredAngle (northLine d northPoleImpulse t) h s) 0

theorem actual_closed_cell_angle_pole_exists (d : NorthLengthVariation) (B : ClosedBranchAt d)
    (i : ClosedHingeIndex) (c : Bool×Fin 3) :
    HasDerivAt (fun t => closedCellAngle (northLine d northPoleImpulse t) i c)
      (allRegisteredAnglePole d (.inl i) c) 0 := by
  cases i with
  | inl b =>
    have D := actual_polar_angle_derivative d northPoleImpulse B.2 B.1.1.ne' b c.2
    change HasDerivAt _ (deriv (fun t => polarTurn (northLine d northPoleImpulse t) b c.2) 0) 0
    rwa [D.deriv]
  | inr h =>
    have D := actual_equatorial_angle_derivative d northPoleImpulse B.1 h (decide (c.2=h+1)) (!c.1)
    change HasDerivAt _ (deriv (fun t =>
      eqTurn (northLine d northPoleImpulse t) h (decide (c.2=h+1)) (!c.1)) 0) 0
    rwa [D.deriv]

theorem actual_closed_angle_pole_is_summed_cells (d : NorthLengthVariation) (B : ClosedBranchAt d)
    (i : ClosedHingeIndex) :
    closedAnglePole d i = ∑ s ∈ hingeCells (.pole (closedLink i)), allRegisteredAnglePole d (.inl i) s := by
  have D := HasDerivAt.fun_sum (u:=hingeCells (.pole (closedLink i)))
    (fun s _ => actual_closed_cell_angle_pole_exists d B i s)
  have E := actual_length_directional_derivative (fun q => closedDefect q i) d northPoleImpulse
    ((actual_closed_defect_smooth 1 d B i).differentiableAt (by norm_num))
  exact E.unique (D.congr_of_eventuallyEq (Eventually.of_forall
    (fun t => closed_angle_is_incident_cell_sum (northLine d northPoleImpulse t) i)))

set_option maxHeartbeats 900000 in
theorem actual_exterior_cell_angle_pole_exists (d : NorthLengthVariation) (B : ExteriorBranchAt d)
    (h : RegisteredOpenHinge) (c : Bool×Fin 3) (hc : c∈hingeCells h.hinge) :
    HasDerivAt (fun t => registeredExteriorLocalTurn (northLine d northPoleImpulse t) h c)
      (allRegisteredAnglePole d (.inr h) c) 0 := by
  let U (t : ℝ) := registeredExteriorGram (northLine d northPoleImpulse t) h h.ray0 h.ray0
  let V (t : ℝ) := registeredExteriorGram (northLine d northPoleImpulse t) h (h.ray1 c) (h.ray1 c)
  let G (t : ℝ) := registeredExteriorGram (northLine d northPoleImpulse t) h h.ray0 (h.ray1 c)
  have H (i j : TentVertex) := actual_length_directional_derivative
    (fun q => registeredExteriorGram q h i j) d northPoleImpulse
    ((actual_exterior_projected_gram_smooth 1 d h (B h).1.ne' i j).differentiableAt (by norm_num))
  let du := lengthDirectional (fun q => registeredExteriorGram q h h.ray0 h.ray0) d northPoleImpulse
  let dv := lengthDirectional (fun q => registeredExteriorGram q h (h.ray1 c) (h.ray1 c)) d northPoleImpulse
  let dg := lengthDirectional (fun q => registeredExteriorGram q h h.ray0 (h.ray1 c)) d northPoleImpulse
  have DU : HasDerivAt U du 0 := H _ _
  have DV : HasDerivAt V dv 0 := H _ _
  have DG : HasDerivAt G dg 0 := H _ _
  obtain ⟨u,v,g⟩ := (B h).2 c hc
  have hu : 0<U 0 := by simpa only [U,north_line_zero,registeredExteriorGram] using u
  have hv : 0<V 0 := by simpa only [V,north_line_zero,registeredExteriorGram] using v
  have hg : 0<(G 0)^2-U 0*V 0 := by simpa only [U,V,G,north_line_zero,registeredExteriorGram] using g
  have D := canonical_gram_angle_bracket (u:=U) (v:=V) (g:=G) hu hv hg DU DV DG
  change HasDerivAt (fun t => canonicalGramTurn (U t) (V t) (G t))
    (deriv (fun t => canonicalGramTurn (U t) (V t) (G t)) 0) 0
  rwa [D.deriv]

theorem actual_exterior_pole_gradient_is_pure_angles (charge : ℝ) (anchor : RegisteredOpenHinge→ℝ)
    (d : NorthLengthVariation) (B : ExteriorBranchAt d) :
    anchoredExteriorPoleGradient (registeredExteriorAction charge anchor) d =
      charge*∑ h : RegisteredOpenHinge, registeredExteriorArea d h*
        ∑ c∈hingeCells h.hinge, allRegisteredAnglePole d (.inr h) c := by
  have H (h : RegisteredOpenHinge) :=
    (HasDerivAt.fun_sum (u:=hingeCells h.hinge) (fun c hc =>
      actual_exterior_cell_angle_pole_exists d B h c hc)).const_add (anchor h)
  have W := (HasDerivAt.fun_sum (u:=Finset.univ) (fun (h : RegisteredOpenHinge) _ =>
    (H h).const_mul (registeredExteriorArea d h))).const_mul charge
  have W' : HasDerivAt (fun t => registeredExteriorAction charge anchor (northLine d northPoleImpulse t))
      (charge*∑ h : RegisteredOpenHinge, registeredExteriorArea d h*
        ∑ c∈hingeCells h.hinge, allRegisteredAnglePole d (.inr h) c) 0 := by
    simpa only [registeredExteriorAction,registeredExteriorTurn,actual_open_area_is_constant_in_pole_direction] using W
  exact (actual_length_directional_derivative (registeredExteriorAction charge anchor) d northPoleImpulse
    ((actual_exterior_action_smooth 1 d B charge anchor).differentiableAt (by norm_num))).unique W'

def actualCellPoleAngularWork (d : NorthLengthVariation) (c : Bool×Fin 3) : ℝ :=
  ∑ h ∈ registeredCellHinges c, allRegisteredArea d h*allRegisteredAnglePole d h c

set_option maxHeartbeats 1000000 in
/-- The exact full angular residual is a sum over actual simplex
wedges, with no unidentified horizon or endpoint contribution. A fixed
anchor never enters these rates. -/
theorem actual_full_angular_residual_regroup (charge : ℝ) (anchor : RegisteredOpenHinge→ℝ)
    (d : NorthLengthVariation) (C : ClosedBranchAt d) (B : ExteriorBranchAt d) :
    fullPoleAngularResidual charge (registeredExteriorAction charge anchor) d =
      charge*∑ c : Bool×Fin 3, actualCellPoleAngularWork d c := by
  rw [fullPoleAngularResidual,actual_exterior_pole_gradient_is_pure_angles charge anchor d B]
  unfold closedAngularPoleWork
  simp_rw [actual_closed_angle_pole_is_summed_cells d C]
  unfold actualCellPoleAngularWork registeredCellHinges
  rw [← mul_add]
  congr 1
  have E : (∑ i : ClosedHingeIndex, closedArea d i*
      ∑ c∈hingeCells (.pole (closedLink i)), allRegisteredAnglePole d (.inl i) c) +
      (∑ h : RegisteredOpenHinge, registeredExteriorArea d h*
        ∑ c∈hingeCells h.hinge, allRegisteredAnglePole d (.inr h) c) =
      ∑ h : AllRegisteredHinge, allRegisteredArea d h*
        ∑ c∈hingeCells (allRegisteredHinge h), allRegisteredAnglePole d h c := by
    exact (Fintype.sum_sum_type (fun h : AllRegisteredHinge =>
      allRegisteredArea d h * ∑ c ∈ hingeCells (allRegisteredHinge h), allRegisteredAnglePole d h c)).symm
  rw [E]
  simp only [Finset.mul_sum,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_mem,Finset.univ_inter]

theorem actual_full_angular_residual_anchor_invariant (charge : ℝ)
    (a b : RegisteredOpenHinge→ℝ) (d : NorthLengthVariation) (C : ClosedBranchAt d)
    (B : ExteriorBranchAt d) :
    fullPoleAngularResidual charge (registeredExteriorAction charge a) d =
      fullPoleAngularResidual charge (registeredExteriorAction charge b) d :=
  (actual_full_angular_residual_regroup charge a d C B).trans
    (actual_full_angular_residual_regroup charge b d C B).symm

#print axioms closed_angle_is_incident_cell_sum
#print axioms actual_exterior_pole_gradient_is_pure_angles
#print axioms actual_full_angular_residual_regroup
end
end SAQG.Causal.FacetTransport
