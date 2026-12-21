import S09Remainder

/-! Cartesian readout of the curved width direction. This supplies the
width components of all the spatial rows directly from the chart. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.S09
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

open ContinuousLinearMap
variable (p : ChartParameters)
abbrev N (q : MI) := actualCircularWidthNormal p q
abbrev τ (q : MI) := actualCircularArcTangent p q
abbrev phaseRate (q d : MI) := scalarPartial (actualCircularArcPhase p) d q
abbrev R (q : MI) := literalQuietArcRadius q

theorem pairL (κ a : ℝ) (v u : Tangent) :
    targetPair κ (a • v) u = a * targetPair κ v u := (targetLowering κ u).map_smul a v

theorem pairR (κ a : ℝ) (v u : Tangent) :
    targetPair κ v (a • u) = a * targetPair κ v u := by
  rw [targetPair_symm,pairL,targetPair_symm]

theorem arc_velocity (q : MI) (hp : AnalyticAt ℝ (actualCircularArcPhase p) q) (d : MI) :
    targetPair p.κ (vel p q d) (N p q) = d.2 2 ∧
    targetPair p.κ (vel p q d) (τ p q) = R q * phaseRate p q d := by
  let w : MI →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 13=>ℝ) 2).comp
      (ContinuousLinearMap.snd ℝ Spacetime FieldOffsets)
  have hr : HasFDerivAt literalQuietArcRadius w q := w.hasFDerivAt.const_add 1
  let l := actualCircularArcPhase p
  have a : (vel p q d).1 1 = R q * (-Real.sin (l q) * phaseRate p q d) + Real.cos (l q)*d.2 2 := by
    change fderiv ℝ (fun x => literalQuietArcRadius x * Real.cos (l x)) q d = _
    rw [(hr.fun_mul hp.differentiableAt.hasFDerivAt.cos).fderiv]
    rfl
  have b : (vel p q d).1 2 = R q * (Real.cos (l q) * phaseRate p q d) + Real.sin (l q)*d.2 2 := by
    change fderiv ℝ (fun x => 2 + literalQuietArcRadius x * Real.sin (l x)) q d = _
    rw [((hr.fun_mul hp.differentiableAt.hasFDerivAt.sin).const_add 2).fderiv]
    rfl
  have ca (W : Tangent) : targetPair p.κ W (N p q) =
      W.1 1 * Real.cos (l q) + W.1 2 * Real.sin (l q) := by
    simp [targetPair,laboratoryPair,N,actualCircularWidthNormal,pair,l]
  have cb (W : Tangent) : targetPair p.κ W (τ p q) =
      W.1 1 * (-Real.sin (l q)) + W.1 2 * Real.cos (l q) := by
    simp [targetPair,laboratoryPair,τ,actualCircularArcTangent,pair,l]
  rw [ca,cb,a,b]
  constructor
  · linear_combination d.2 2 * Real.sin_sq_add_cos_sq (l q)
  · linear_combination R q * phaseRate p q d * Real.sin_sq_add_cos_sq (l q)

theorem arc_second (q : MI) (h : field p q) (hp : AnalyticAt ℝ (actualCircularArcPhase p) q)
    (u v : MI) :
    targetPair p.κ (form p q u v) (N p q) = -(phaseRate p q u * (R q * phaseRate p q v)) := by
  have E := target_pair_partial p.κ (U:=movingU p) (C:=movingInv p)
    (targetVelocity_analytic h.lab h.compact h.inverse v) (actual_circular_width_normal_analytic p q hp) u
  have Eq : (fun x => targetPair p.κ (vel p x v) (N p x)) =ᶠ[𝓝 q] fun _ => v.2 2 :=
    hp.eventually_analyticAt.mono fun x hx => (arc_velocity p x hx v).1
  have z : scalarPartial (fun x => targetPair p.κ (vel p x v) (N p x)) u q = 0 := by
    unfold scalarPartial
    rw [Eq.fderiv_eq]; simp
  change scalarPartial (fun x => targetPair p.κ (vel p x v) (N p x)) u q =
    targetPair p.κ (form p q u v) (N p q) +
      targetPair p.κ (vel p q v) (covariant (movingU p) (movingInv p) (actualCircularWidthNormal p) u q) at E
  rw [z,actual_circular_width_covariant_derivative p _ _ q u hp,pairR,
    (arc_velocity p q hp v).2] at E
  exact eq_neg_of_add_eq_zero_left E.symm

theorem width_unit (q : MI) : targetPair p.κ (N p q) (N p q) = 1 := by
  simp [N,actualCircularWidthNormal,targetPair,laboratoryPair,pair,←sq,Real.cos_sq_add_sin_sq]

theorem time_no_width : T.2 2 = 0 := by simp [T,literalQuietTimeAxis,quietTimeWidthShift]

theorem arc_time_rate (q : MI) (hp : AnalyticAt ℝ (actualCircularArcPhase p) q) :
    phaseRate p q T = Real.sinh p.η := by
  have d : HasDerivAt (fun t : ℝ => q+t • T) T 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const T).const_add q
  have H := hp.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 d (by simp)
  have e : (fun t : ℝ => actualCircularArcPhase p (q+t • T)) =
      fun t => actualCircularArcPhase p q + Real.sinh p.η*t := by
    funext t
    rw [show t • T = quietTimeWidthShift t 0 from timeScale t]
    unfold actualCircularArcPhase arcSource
    simp [quietTimeWidthShift,ct,cx,cz,mul_add]; ring
  apply HasDerivAt.unique H
  change HasDerivAt (fun t : ℝ => actualCircularArcPhase p (q+t • T)) (Real.sinh p.η) 0
  rw [e]
  simpa only [id_eq,mul_one] using
    ((hasDerivAt_id (0:ℝ)).const_mul (Real.sinh p.η)).const_add (actualCircularArcPhase p q)

#print axioms arc_second
#print axioms arc_time_rate
end
end SAQG.Sections.Gravity.MaterialGramConnection.S09
