import Causal.ClosedInteriorAction

/-! Source wedge:row with all five actual closed hinges. We identify the
pole row of the true C² closed action, including its angular residual.
Exterior variations enter separately; no Schläfli cancellation is
asserted for the isolated closed interior action. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 800000

def lengthDirectional (f : NorthLengthVariation→ℝ) (d v : NorthLengthVariation) : ℝ :=
  fderiv ℝ f d v

theorem actual_length_directional_derivative (f : NorthLengthVariation→ℝ)
    (d v : NorthLengthVariation) (Df : DifferentiableAt ℝ f d) :
    HasDerivAt (fun t => f (northLine d v t)) (lengthDirectional f d v) 0 := by
  have L := (((hasDerivAt_id (0:ℝ)).smul_const v).const_add d)
  have H := HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) Df.hasFDerivAt L (by simp)
  have V := H.congr_of_eventuallyEq (f₁ := fun t => f (northLine d v t))
    (Filter.Eventually.of_forall (fun _ => by rfl))
  simpa only [lengthDirectional,one_smul] using V

theorem actual_closed_defect_directional_eq (d v : NorthLengthVariation) (B : ClosedBranchAt d)
    (i : ClosedHingeIndex) :
    lengthDirectional (fun q => closedDefect q i) d v=closedDefectSlope d v i :=
  (actual_length_directional_derivative (fun q => closedDefect q i) d v
    ((actual_closed_defect_smooth 1 d B i).differentiableAt (by norm_num))).unique
    (actual_closed_defect_derivative d v B i)

def closedAnglePole (d : NorthLengthVariation) (i : ClosedHingeIndex) : ℝ :=
  lengthDirectional (fun q => closedDefect q i) d northPoleImpulse

def closedPoleWork (charge : ℝ) (d : NorthLengthVariation) : ℝ :=
  charge*∑ i : ClosedHingeIndex, closedAreaPole d i*closedDefect d i

def closedAngularPoleWork (charge : ℝ) (d : NorthLengthVariation) : ℝ :=
  charge*∑ i : ClosedHingeIndex, closedArea d i*closedAnglePole d i

def closedPoleGradient (charge : ℝ) (d : NorthLengthVariation) : ℝ :=
  lengthDirectional (closedAction charge) d northPoleImpulse

/-- Product-rule identity for the actual closed action. The last term is
not discarded even in the developed reference. -/
theorem actual_closed_pole_gradient (charge : ℝ) (d : NorthLengthVariation) (B : ClosedBranchAt d) :
    closedPoleGradient charge d=closedPoleWork charge d+closedAngularPoleWork charge d := by
  have I (i : ClosedHingeIndex) :
      HasDerivAt (fun t => closedDefect (northLine d northPoleImpulse t) i) (closedAnglePole d i) 0 :=
    actual_length_directional_derivative (fun q => closedDefect q i) d northPoleImpulse
      ((actual_closed_defect_smooth 1 d B i).differentiableAt (by norm_num))
  have H := (HasDerivAt.fun_sum (u:=Finset.univ) (fun (i : ClosedHingeIndex) _ =>
    (actual_closed_area_pole_derivative d B i).mul (I i))).const_mul charge
  have H' : HasDerivAt (fun t => closedAction charge (northLine d northPoleImpulse t))
      (closedPoleWork charge d+closedAngularPoleWork charge d) 0 := by
    simpa only [closedAction,closedPoleWork,closedAngularPoleWork, north_line_zero,
      Pi.mul_apply, Finset.sum_add_distrib, mul_add] using H
  exact (actual_length_directional_derivative (closedAction charge) d northPoleImpulse
    ((actual_closed_action_smooth 2 d B charge).differentiableAt (by norm_num))).unique H'

def closedPoleRow (charge : ℝ) (d v : NorthLengthVariation) : ℝ :=
  charge*∑ i : ClosedHingeIndex,
    (lengthDirectional (fun q => closedAreaPole q i) d v*closedDefect d i+
      closedAreaPole d i*closedDefectSlope d v i)

def closedReferencePoleRow (charge : ℝ) (v : NorthLengthVariation) : ℝ :=
  charge*∑ i : ClosedHingeIndex, closedAreaPole 0 i*closedDefectSlope 0 v i

theorem actual_closed_pole_work_derivative (charge : ℝ) (d v : NorthLengthVariation) (B : ClosedBranchAt d) :
    HasDerivAt (fun t => closedPoleWork charge (northLine d v t)) (closedPoleRow charge d v) 0 := by
  have I (i : ClosedHingeIndex) :=
    actual_length_directional_derivative (fun q => closedAreaPole q i) d v
      ((actual_closed_area_pole_smooth 1 d B i).differentiableAt (by norm_num))
  have H := (HasDerivAt.fun_sum (u:=Finset.univ) (fun (i : ClosedHingeIndex) _ =>
    (I i).mul (actual_closed_defect_derivative d v B i))).const_mul charge
  simpa only [closedPoleWork,closedPoleRow,north_line_zero,Pi.mul_apply] using H

theorem actual_closed_flat_reference_pole_row (charge : ℝ) (v : NorthLengthVariation) :
    HasDerivAt (fun t => closedPoleWork charge (northLine 0 v t)) (closedReferencePoleRow charge v) 0 := by
  simpa only [closedPoleRow,closedReferencePoleRow,actual_closed_defects_reference_zero,mul_zero,zero_add]
    using actual_closed_pole_work_derivative charge 0 v actual_closed_reference_branch

theorem actual_closed_angular_pole_smooth (charge : ℝ) (d : NorthLengthVariation) (B : ClosedBranchAt d) :
    ContDiffAt ℝ 1 (closedAngularPoleWork charge) d := by
  have H (i : ClosedHingeIndex) : ContDiffAt ℝ 1 (fun q => closedAnglePole q i) d := by
    unfold closedAnglePole lengthDirectional
    exact ((actual_closed_defect_smooth 2 d B i).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  exact contDiffAt_const.mul (ContDiffAt.sum (fun i _ =>
    (actual_closed_area_smooth 1 d B i).mul (H i)))

theorem actual_closed_pole_gradient_smooth (charge : ℝ) (d : NorthLengthVariation) (B : ClosedBranchAt d) :
    ContDiffAt ℝ 1 (closedPoleGradient charge) d := by
  unfold closedPoleGradient lengthDirectional
  exact ((actual_closed_action_smooth 2 d B charge).fderiv_right (by norm_num)).clm_apply contDiffAt_const

/-- Exact mixed second variation of the actual five-hinge action, in the
pole/direction pair, with the angular work differentiated rather than
wrongly dropped. -/
theorem actual_closed_hessian_pole_row (charge : ℝ) (S : Set NorthLengthVariation) (ho : IsOpen S)
    (hS : ∀ d∈S, ClosedBranchAt d) (d v : NorthLengthVariation) (hd : d∈S) :
    lengthDirectional (closedPoleGradient charge) d v =
      closedPoleRow charge d v+lengthDirectional (closedAngularPoleWork charge) d v := by
  have B := hS d hd
  have hn : northLine d v 0∈S := by simpa only [north_line_zero] using hd
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), northLine d v t∈S :=
    (north_line_smooth 1 d v).continuous.continuousAt.eventually (ho.mem_nhds hn)
  have H := (actual_closed_pole_work_derivative charge d v B).add
    (actual_length_directional_derivative (closedAngularPoleWork charge) d v
      ((actual_closed_angular_pole_smooth charge d B).differentiableAt (by norm_num)))
  have H' := H.congr_of_eventuallyEq (f₁ := fun t => closedPoleGradient charge (northLine d v t)) (by
    filter_upwards [ev] with t ht
    exact actual_closed_pole_gradient charge _ (hS _ ht))
  exact (actual_length_directional_derivative (closedPoleGradient charge) d v
    ((actual_closed_pole_gradient_smooth charge d B).differentiableAt (by norm_num))).unique H'

theorem actual_closed_reference_hessian (charge : ℝ) (v : NorthLengthVariation) :
    lengthDirectional (closedPoleGradient charge) 0 v =
      closedReferencePoleRow charge v+lengthDirectional (closedAngularPoleWork charge) 0 v := by
  obtain ⟨S,ho,h₀,hS⟩ := actual_all_closed_stars_common_open
  simpa only [closedPoleRow,closedReferencePoleRow,actual_closed_defects_reference_zero,mul_zero,zero_add]
    using actual_closed_hessian_pole_row charge S ho hS 0 v h₀

/-- An independently chosen exterior action contributes its own pole
variation. The total residual below is where the full boundary/angle
Schläfli identity, if separately established, must be applied. -/
def anchoredExteriorPoleGradient (exterior : NorthLengthVariation→ℝ) (q : NorthLengthVariation) : ℝ :=
  lengthDirectional exterior q northPoleImpulse

theorem actual_pole_response_with_exterior (charge : ℝ) (exterior : NorthLengthVariation→ℝ)
    (d : NorthLengthVariation) (B : ClosedBranchAt d) (E : DifferentiableAt ℝ exterior d) :
    lengthDirectional (fun q => closedAction charge q+exterior q) d northPoleImpulse =
      closedPoleWork charge d+(closedAngularPoleWork charge d+anchoredExteriorPoleGradient exterior d) := by
  have CL := (actual_closed_action_smooth 2 d B charge).differentiableAt (by norm_num)
  have HE := actual_length_directional_derivative exterior d northPoleImpulse E
  have HC := actual_length_directional_derivative (closedAction charge) d northPoleImpulse CL
  have H := (actual_length_directional_derivative (fun q => closedAction charge q+exterior q)
    d northPoleImpulse (CL.add E)).unique (HC.add HE)
  change _ = closedPoleGradient charge d+anchoredExteriorPoleGradient exterior d at H
  rw [H,actual_closed_pole_gradient charge d B,add_assoc]

def fullPoleGradientWithExterior (charge : ℝ) (exterior : NorthLengthVariation→ℝ)
    (q : NorthLengthVariation) : ℝ :=
  lengthDirectional (fun d => closedAction charge d+exterior d) q northPoleImpulse

def fullPoleAngularResidual (charge : ℝ) (exterior : NorthLengthVariation→ℝ)
    (q : NorthLengthVariation) : ℝ :=
  closedAngularPoleWork charge q+anchoredExteriorPoleGradient exterior q

/-- The true reference action Hessian separates into the checked
five-star Regge row and the *explicit* combined angular/exterior row.
This does not assume that the second summand is zero. -/
theorem actual_reference_hessian_with_exterior (charge : ℝ) (exterior : NorthLengthVariation→ℝ)
    (E : ∀ᶠ d in 𝓝 (0 : NorthLengthVariation), ContDiffAt ℝ 2 exterior d)
    (v : NorthLengthVariation) :
    lengthDirectional (fullPoleGradientWithExterior charge exterior) 0 v =
      closedReferencePoleRow charge v+lengthDirectional (fullPoleAngularResidual charge exterior) 0 v := by
  let B := actual_closed_reference_branch
  have E0 := E.self_of_nhds
  have C : ContDiffAt ℝ 2 (fun d => closedAction charge d+exterior d) 0 :=
    (actual_closed_action_smooth 2 0 B charge).add E0
  have D : ContDiffAt ℝ 1 (fullPoleGradientWithExterior charge exterior) 0 :=
    (C.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have Dext : ContDiffAt ℝ 1 (anchoredExteriorPoleGradient exterior) 0 :=
    (E0.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have R : ContDiffAt ℝ 1 (fullPoleAngularResidual charge exterior) 0 :=
    (actual_closed_angular_pole_smooth charge 0 B).add Dext
  obtain ⟨S,ho,h₀,hS⟩ := actual_all_closed_stars_common_open
  have hn : northLine 0 v 0∈S := by simpa only [north_line_zero] using h₀
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), northLine 0 v t∈S :=
    (north_line_smooth 1 0 v).continuous.continuousAt.eventually (ho.mem_nhds hn)
  have evE : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ 2 exterior (northLine 0 v t) := by
    have e : ∀ᶠ d in 𝓝 (northLine 0 v 0), ContDiffAt ℝ 2 exterior d := by
      rw [north_line_zero]
      exact E
    exact (north_line_smooth 1 0 v).continuous.continuousAt.eventually e
  have H := (actual_closed_flat_reference_pole_row charge v).add
    (actual_length_directional_derivative (fullPoleAngularResidual charge exterior) 0 v
      (R.differentiableAt (by norm_num)))
  have H' := H.congr_of_eventuallyEq (f₁ := fun t =>
    fullPoleGradientWithExterior charge exterior (northLine 0 v t)) (by
    filter_upwards [ev,evE] with t ht htE
    exact actual_pole_response_with_exterior charge exterior _ (hS _ ht) (htE.differentiableAt (by norm_num)))
  exact (actual_length_directional_derivative (fullPoleGradientWithExterior charge exterior) 0 v
    (D.differentiableAt (by norm_num))).unique H'

#print axioms actual_closed_pole_gradient
#print axioms actual_closed_reference_hessian
#print axioms actual_pole_response_with_exterior
#print axioms actual_reference_hessian_with_exterior
end
end SAQG.Causal.FacetTransport
