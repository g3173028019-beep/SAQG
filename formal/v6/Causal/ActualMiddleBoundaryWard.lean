import Causal.ActualMiddleTurnFirstJet

/-! The actual area-weighted MIDDLE-BOUNDARY part of the differentiated
action equation. A shared probe can be any common middle leg variation;
the two endpoint areas have identical derivatives against that probe.
This does not assert the separate five closed-star contributions. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 500000

private theorem middleProbeAreaPath_eq {x m y Q : ℝ} (u v w : TipDirections)
    (p q : NorthLengthVariation)
    (P : ∀ i, northLengthChange p .new (.shell i)=northLengthChange q .old (.shell i))
    (e : ShellEdge) (t : ℝ) :
    (fun k => registeredExteriorArea
      (northLine (northLine (heightRegistration x m) (actualFlatMiddleVariation x m Q u v) t) p k) (.new e)) =
    (fun k => registeredExteriorArea
      (northLine (northLine (heightRegistration m y) (actualFlatMiddleVariation m y Q v w) t) q k) (.old e)) := by
  funext k
  unfold registeredExteriorArea
  simp only [RegisteredOpenHinge.base,RegisteredOpenHinge.edge]
  have M (i : Link) : referenceVaried
      (northLine (northLine (heightRegistration x m) (actualFlatMiddleVariation x m Q u v) t) p k) .new (.shell i) =
      referenceVaried
      (northLine (northLine (heightRegistration m y) (actualFlatMiddleVariation m y Q v w) t) q k) .old (.shell i) := by
    let L := northLine (heightRegistration x m) (actualFlatMiddleVariation x m Q u v) t
    let R := northLine (heightRegistration m y) (actualFlatMiddleVariation m y Q v w) t
    change referenceVaried (northLine L p k) .new (.shell i)=
      referenceVaried (northLine R q k) .old (.shell i)
    rw [reference_length_line_value L p .new (.shell i) k,
      reference_length_line_value R q .old (.shell i) k,P i]
    exact congrArg (·+k*northLengthChange q .old (.shell i))
      (actual_flat_middle_affine_legs_match x m y Q u v w i t)
  rw [M e.first,M e.second,varying_fixes_shell,varying_fixes_shell]

private theorem middleProbeAreaVelocity_match {x m y : ℝ} (X : 1≤x) (W : x<m) (V : m<y)
    (Y : y≤3) (Q : ℝ) (u v w : TipDirections) (p q : NorthLengthVariation)
    (P : ∀ i, northLengthChange p .new (.shell i)=northLengthChange q .old (.shell i))
    (e : ShellEdge) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      lengthDirectional (fun d => registeredExteriorArea d (.new e))
        (northLine (heightRegistration x m) (actualFlatMiddleVariation x m Q u v) t) p =
      lengthDirectional (fun d => registeredExteriorArea d (.old e))
        (northLine (heightRegistration m y) (actualFlatMiddleVariation m y Q v w) t) q := by
  let L := fun t => northLine (heightRegistration x m) (actualFlatMiddleVariation x m Q u v) t
  let R := fun t => northLine (heightRegistration m y) (actualFlatMiddleVariation m y Q v w) t
  have Lt : 0<registeredExteriorTangentDet (L 0) (.new e) := by
    simpa only [L,north_line_zero] using (actual_all_height_exterior_branch X W (V.le.trans Y) (.new e)).1
  have Rt : 0<registeredExteriorTangentDet (R 0) (.old e) := by
    simpa only [R,north_line_zero] using (actual_all_height_exterior_branch (X.trans W.le) V Y (.old e)).1
  have lc : Continuous L := (north_line_smooth 1 _ _).continuous
  have rc : Continuous R := (north_line_smooth 1 _ _).continuous
  have C₁ := (actual_exterior_tangent_smooth 1 (.new e)).continuous.comp lc
  have C₂ := (actual_exterior_tangent_smooth 1 (.old e)).continuous.comp rc
  filter_upwards [C₁.continuousAt.eventually (eventually_gt_nhds Lt),
      C₂.continuousAt.eventually (eventually_gt_nhds Rt)] with t l0 r0
  have D₁ := actual_length_directional_derivative (fun d => registeredExteriorArea d (.new e)) (L t) p
    ((actual_exterior_area_smooth 1 (L t) (.new e) l0).differentiableAt (by norm_num))
  have D₂ := actual_length_directional_derivative (fun d => registeredExteriorArea d (.old e)) (R t) q
    ((actual_exterior_area_smooth 1 (R t) (.old e) r0).differentiableAt (by norm_num))
  have J : (fun k => registeredExteriorArea (northLine (L t) p k) (.new e))=
      (fun k => registeredExteriorArea (northLine (R t) q k) (.old e)) :=
    middleProbeAreaPath_eq u v w p q P e t
  rw [J] at D₁
  exact D₁.unique D₂

theorem actual_middle_matched_area_force_first_derivative {x m y : ℝ} (X : 1≤x) (W : x<m) (V : m<y)
    (Y : y≤3) (Q : ℝ) (u v w : TipDirections) (p q : NorthLengthVariation)
    (P : ∀ i, northLengthChange p .new (.shell i)=northLengthChange q .old (.shell i))
    (α β : RegisteredOpenHinge→ℝ) (e : ShellEdge) (A : α (.new e)+β (.old e)=0) :
    let L := fun t => northLine (heightRegistration x m) (actualFlatMiddleVariation x m Q u v) t
    let R := fun t => northLine (heightRegistration m y) (actualFlatMiddleVariation m y Q v w) t
    HasDerivAt (fun t =>
      lengthDirectional (fun d => registeredExteriorArea d (.new e)) (L t) p*
        registeredExteriorTurn α (L t) (.new e) +
      lengthDirectional (fun d => registeredExteriorArea d (.old e)) (R t) q*
        registeredExteriorTurn β (R t) (.old e)) 0 0 := by
  let L := fun t => northLine (heightRegistration x m) (actualFlatMiddleVariation x m Q u v) t
  let R := fun t => northLine (heightRegistration m y) (actualFlatMiddleVariation m y Q v w) t
  let wL := fun t => lengthDirectional (fun d => registeredExteriorArea d (.new e)) (L t) p
  let wR := fun t => lengthDirectional (fun d => registeredExteriorArea d (.old e)) (R t) q
  let θL := fun t => registeredExteriorTurn α (L t) (.new e)
  let θR := fun t => registeredExteriorTurn β (R t) (.old e)
  have wD : DifferentiableAt ℝ wL 0 := by
    have T := (actual_all_height_exterior_branch X W (V.le.trans Y) (.new e)).1
    have S := (actual_exterior_area_smooth 2 (heightRegistration x m) (.new e) T).fderiv_right (m:=1) (by norm_num)
    have f := (S.clm_apply (contDiffAt_const (c:=p))).differentiableAt (by norm_num)
    have G := (north_line_smooth 1 (heightRegistration x m)
      (actualFlatMiddleVariation x m Q u v)).differentiable (by norm_num) 0
    have F : L 0=heightRegistration x m := north_line_zero _ _
    rw [← F] at f
    exact f.comp 0 G
  have θD : HasDerivAt (fun t => θL t+θR t) 0 0 :=
    actual_middle_fixed_shell_angle_sum_first_derivative X W V Y Q u v w α β e
  have θ0 : θL 0+θR 0=0 := by
    have H := (actual_middle_registered_turns_cancel_matched_anchors X W V Y Q u v w e α β A).self_of_nhds
    have H₁ : actualFlatMiddleStepSq x m Q u v 0=referenceVaried (heightRegistration x m) :=
      funext fun i => funext fun j => actual_middle_flat_step_sq_initial x m Q u v i j
    have H₂ : actualFlatMiddleStepSq m y Q v w 0=referenceVaried (heightRegistration m y) :=
      funext fun i => funext fun j => actual_middle_flat_step_sq_initial m y Q v w i j
    rw [H₁,H₂] at H
    simpa only [θL,θR,L,R,north_line_zero,registeredExteriorTurn,registeredExteriorLocalTurn,
      registeredExteriorGram,middleFlatRegisteredTurn,middleFlatRegisteredLocalTurn] using H
  have J := wD.hasDerivAt.mul θD
  have J0 : HasDerivAt (fun t => wL t*(θL t+θR t)) 0 0 := by
    change HasDerivAt (wL*(fun t => θL t+θR t)) 0 0
    simpa only [θ0,mul_zero,add_zero] using J
  have E : ∀ᶠ t in 𝓝 (0:ℝ), wL t=wR t := middleProbeAreaVelocity_match X W V Y Q u v w p q P e
  change HasDerivAt (fun t => wL t*θL t+wR t*θR t) 0 0
  refine J0.congr_of_eventuallyEq ?_
  filter_upwards [E] with t ht
  rw [← ht,mul_add]

theorem actual_middle_all_area_force_first_derivative {x m y : ℝ} (X : 1≤x) (W : x<m) (V : m<y)
    (Y : y≤3) (Q : ℝ) (u v w : TipDirections) (p q : NorthLengthVariation)
    (P : ∀ i, northLengthChange p .new (.shell i)=northLengthChange q .old (.shell i))
    (α β : RegisteredOpenHinge→ℝ) (A : ∀ e, α (.new e)+β (.old e)=0) :
    let L := fun t => northLine (heightRegistration x m) (actualFlatMiddleVariation x m Q u v) t
    let R := fun t => northLine (heightRegistration m y) (actualFlatMiddleVariation m y Q v w) t
    HasDerivAt (fun t => ∑ e : ShellEdge,
      (lengthDirectional (fun d => registeredExteriorArea d (.new e)) (L t) p*
        registeredExteriorTurn α (L t) (.new e) +
      lengthDirectional (fun d => registeredExteriorArea d (.old e)) (R t) q*
        registeredExteriorTurn β (R t) (.old e))) 0 0 := by
  have H := HasDerivAt.fun_sum (u:=Finset.univ) (fun (e : ShellEdge) _ =>
    actual_middle_matched_area_force_first_derivative X W V Y Q u v w p q P α β e (A e))
  simpa only [Finset.sum_const_zero] using H

#print axioms actual_middle_matched_area_force_first_derivative
#print axioms actual_middle_all_area_force_first_derivative
end
end SAQG.Causal.FacetTransport
