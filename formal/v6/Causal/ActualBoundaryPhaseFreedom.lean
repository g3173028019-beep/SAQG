import Causal.ActualDiagonalSchur

/-! The two diagonal phase coefficients are not supplied by the mixed
row. Two true open triangle anchors independently alter the stationary
endpoint curvatures and leave the pole equation unchanged. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1900000

def oldPhaseHinge : RegisteredOpenHinge := .old (.north 0)
def newPhaseHinge : RegisteredOpenHinge := .new (.south 0)

def chosenEndAnchor (l r : ℝ) : RegisteredOpenHinge→ℝ :=
  Pi.single oldPhaseHinge l + Pi.single newPhaseHinge r

def oldPhaseAreaPath (t : ℝ) : ℝ :=
  hingeArea (referenceVaried 0 .old (.shell .E₁)) (referenceVaried 0 .old (.shell .U)+t)
    (referenceVaried 0 (.shell .E₁) (.shell .U))
def newPhaseAreaPath (t : ℝ) : ℝ :=
  hingeArea (referenceVaried 0 .new (.shell .E₁)) (referenceVaried 0 .new (.shell .V)+t)
    (referenceVaried 0 (.shell .E₁) (.shell .V))

theorem actual_old_phase_area_readback (z : UVEndpoint) (p : ℝ) :
    registeredExteriorArea (actualLengthSlice (z,p)) oldPhaseHinge=oldPhaseAreaPath z.1 := by
  rw [actual_length_slice_value]
  norm_num [registeredExteriorArea,oldPhaseHinge,RegisteredOpenHinge.base,RegisteredOpenHinge.edge,
    ShellEdge.first,ShellEdge.second,equatorialVertex,oldPhaseAreaPath,referenceVaried,northLengthChange,
    oldLengthSlot,newLengthSlot,oldUControl,newVControl,referenceControl,referenceControlSlot,
    northPoleImpulse,Pi.single_apply,Pi.add_apply,Pi.smul_apply,Fin.ext_iff]

theorem actual_new_phase_area_readback (z : UVEndpoint) (p : ℝ) :
    registeredExteriorArea (actualLengthSlice (z,p)) newPhaseHinge=newPhaseAreaPath z.2 := by
  rw [actual_length_slice_value]
  norm_num [registeredExteriorArea,newPhaseHinge,RegisteredOpenHinge.base,RegisteredOpenHinge.edge,
    ShellEdge.first,ShellEdge.second,equatorialVertex,newPhaseAreaPath,referenceVaried,northLengthChange,
    oldLengthSlot,newLengthSlot,oldUControl,newVControl,referenceControl,referenceControlSlot,
    northPoleImpulse,Pi.single_apply,Pi.add_apply,Pi.smul_apply,Fin.ext_iff]

theorem actual_stationary_section_anchor_difference (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (ψ : UVEndpoint→ℝ) (l r : ℝ) (z : UVEndpoint) :
    actualStationaryReduced c (fun h => a h+chosenEndAnchor l r h) ψ z =
      actualStationaryReduced c a ψ z+c*(l*oldPhaseAreaPath z.1+r*newPhaseAreaPath z.2) := by
  unfold actualStationaryReduced actualRegisteredTotal
  simp only [Function.comp_apply,registered_exterior_anchor_difference,← add_assoc]
  unfold registeredAnchorShift chosenEndAnchor
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,Pi.single_apply,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  unfold actualStationaryLift
  rw [actual_old_phase_area_readback,actual_new_phase_area_readback]
  ring

def phaseAreaDisc (a b w t : ℝ) : ℝ := triangleDiscriminant a (b+t) w
def phaseAreaSlope (a b w t : ℝ) : ℝ := (a+w-b-t)/(4*√(phaseAreaDisc a b w t))

private theorem chosen_area_disc_derivative (a b w t : ℝ) :
    HasDerivAt (phaseAreaDisc a b w) (2*(a+w-b-t)) t := by
  have E : phaseAreaDisc a b w =
      fun x => triangleDiscriminant a b w+2*(a+w-b)*x-x^2 := by
    funext x
    unfold phaseAreaDisc triangleDiscriminant
    ring
  rw [E]
  convert ((((hasDerivAt_id t).const_mul (2*(a+w-b))).const_add
    (triangleDiscriminant a b w)).sub ((hasDerivAt_id t).pow 2)) using 1
  · funext x
    rfl
  · simp
    ring

private theorem chosen_area_derivative (a b w t : ℝ) (h : 0<phaseAreaDisc a b w t) :
    HasDerivAt (fun x => hingeArea a (b+x) w) (phaseAreaSlope a b w t) t := by
  unfold hingeArea phaseAreaSlope
  convert ((chosen_area_disc_derivative a b w t).sqrt h.ne').div_const 4 using 1
  · rfl
  · field_simp [(Real.sqrt_pos.2 h).ne']

theorem chosen_area_second_derivative (a b w : ℝ) (h : 0<phaseAreaDisc a b w 0) :
    HasDerivAt (deriv (fun x => hingeArea a (b+x) w))
      (-(1/(4*√(phaseAreaDisc a b w 0)))-(a+w-b)^2/(4*(√(phaseAreaDisc a b w 0))^3)) 0 := by
  have e := (chosen_area_disc_derivative a b w 0).continuousAt.eventually (eventually_gt_nhds h)
  have E : deriv (fun x => hingeArea a (b+x) w) =ᶠ[𝓝 (0:ℝ)] phaseAreaSlope a b w :=
    e.mono (fun t ht => (chosen_area_derivative a b w t ht).deriv)
  have R := ((chosen_area_disc_derivative a b w 0).sqrt h.ne').const_mul 4
  have T := (((hasDerivAt_id (0:ℝ)).const_sub (a+w-b)).div R
    (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 h).ne'))
  apply HasDerivAt.congr_of_eventuallyEq _ E
  unfold phaseAreaSlope
  convert T using 1
  · funext x
    rfl
  · simp
    field_simp [(Real.sqrt_pos.2 h).ne']

private theorem old_phase_discriminant_positive :
    0<phaseAreaDisc (referenceVaried 0 .old (.shell .E₁)) (referenceVaried 0 .old (.shell .U))
      (referenceVaried 0 (.shell .E₁) (.shell .U)) 0 := by
  have H := actual_exterior_area_discriminant 0 oldPhaseHinge
  have G := actual_real_exterior_tangent_margins oldPhaseHinge
  have J : phaseAreaDisc (referenceVaried 0 .old (.shell .E₁)) (referenceVaried 0 .old (.shell .U))
      (referenceVaried 0 (.shell .E₁) (.shell .U)) 0 =
        4*registeredExteriorTangentDet 0 oldPhaseHinge := by
    simpa [phaseAreaDisc,oldPhaseHinge,RegisteredOpenHinge.base,RegisteredOpenHinge.edge,
      ShellEdge.first,ShellEdge.second,equatorialVertex] using H
  rw [J]
  positivity

private theorem new_phase_discriminant_positive :
    0<phaseAreaDisc (referenceVaried 0 .new (.shell .E₁)) (referenceVaried 0 .new (.shell .V))
      (referenceVaried 0 (.shell .E₁) (.shell .V)) 0 := by
  have H := actual_exterior_area_discriminant 0 newPhaseHinge
  have G := actual_real_exterior_tangent_margins newPhaseHinge
  have J : phaseAreaDisc (referenceVaried 0 .new (.shell .E₁)) (referenceVaried 0 .new (.shell .V))
      (referenceVaried 0 (.shell .E₁) (.shell .V)) 0 =
        4*registeredExteriorTangentDet 0 newPhaseHinge := by
    simpa [phaseAreaDisc,newPhaseHinge,RegisteredOpenHinge.base,RegisteredOpenHinge.edge,
      ShellEdge.first,ShellEdge.second,equatorialVertex] using H
  rw [J]
  positivity

private theorem chosen_area_negative_curvature (a b w : ℝ)
    (H : 0<phaseAreaDisc a b w 0) :
    deriv (deriv (fun t => hingeArea a (b+t) w)) 0<0 := by
  rw [(chosen_area_second_derivative a b w H).deriv]
  have p : 0<√(phaseAreaDisc a b w 0) := Real.sqrt_pos.2 H
  have A : 0<1/(4*√(phaseAreaDisc a b w 0)) := by positivity
  have B : 0≤(a+w-b)^2/(4*(√(phaseAreaDisc a b w 0))^3) := by positivity
  linarith

theorem actual_same_cut_anchor_has_nonzero_curvature :
    deriv (deriv oldPhaseAreaPath) 0<0 ∧ deriv (deriv newPhaseAreaPath) 0<0 :=
  ⟨chosen_area_negative_curvature _ _ _ old_phase_discriminant_positive,
   chosen_area_negative_curvature _ _ _ new_phase_discriminant_positive⟩

#print axioms actual_stationary_section_anchor_difference
#print axioms actual_same_cut_anchor_has_nonzero_curvature
end
end SAQG.Causal.FacetTransport
