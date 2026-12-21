import Causal.CutConstraintQuotient
import Causal.ActualAllHeightPhaseExchange

/-! The endpoint gauge dressing of the four differential constraints
can be constructed from the actual left/right endpoint diagonal
blocks of the measured anchored length Hessian and its pole response.
No mixed gauge row is set to zero here, and no agreement of phases
across independently anchored neighboring regions is presumed. -/
namespace SAQG.Causal.FacetTransport
open ContinuousLinearMap
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 470000

local instance : Fintype Link :=
  ⟨{Link.E₁,Link.E₂,Link.E₃,Link.U,Link.V}, by intro j; cases j <;> simp⟩

def measuredCutEndVariation (b outgoing : Bool) (p : ℝ) (z : TipDirections)
    (q : ℝ) : NorthLengthVariation :=
  (p*q) • actualHeightControl b (if outgoing then 2 else 1) +
    ∑ j : Link, tipDifferential p (cutTipCovector z) j •
      (Pi.single ((if outgoing then newLengthSlot else oldLengthSlot) j) (1:ℝ))

private theorem measured_cut_endpoint_zero_tip (b d : Bool) (p q : ℝ) :
    measuredCutEndVariation b d p 0 q=(p*q)•actualHeightControl b (if d then 2 else 1) := by
  unfold measuredCutEndVariation
  have Z (j : Link) : tipDifferential p (cutTipCovector 0) j=0 := by
    cases j <;> simp [tipDifferential,cutTipCovector]
  simp [Z]

def measuredCutEndReducedDiagonal (x y c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (b outgoing : Bool) (z : TipDirections) (q : ℝ) : ℝ :=
  let H := actualHeightHessian c a (heightRegistration x y)
  let e := measuredCutEndVariation b outgoing (if outgoing then y else x) z q
  (H e e-(H e northPoleImpulse)^2/actualAllHeightPoleRow x y c 0)/2

def actualCutConstraintEntrancePhase (x y c : ℝ) (hx : 0<x) (W : x<y) (hc : 0<c)
    (a : RegisteredOpenHinge→ℝ) (b : Bool) : ConstraintPhase :=
  fun z q => q^2/(2*(actualFiniteHeightStep x y c hx W hc).tau)-
    measuredCutEndReducedDiagonal x y c a b false z q

def actualCutConstraintExitPhase (x y c : ℝ) (hx : 0<x) (W : x<y) (hc : 0<c)
    (a : RegisteredOpenHinge→ℝ) (b : Bool) : ConstraintPhase :=
  fun z q => measuredCutEndReducedDiagonal x y c a b true z q-
    q^2/(2*(actualFiniteHeightStep x y c hx W hc).tau)

theorem actual_cut_constraint_end_diagonal_is_measured
    (x y c : ℝ) (a : RegisteredOpenHinge→ℝ) (b d : Bool) (z : TipDirections) (q : ℝ)
    (W : x<y) (B : ExteriorBranchAt (heightRegistration x y)) :
    let H := actualHeightHessian c a (heightRegistration x y)
    let e := measuredCutEndVariation b d (if d then y else x) z q
    let u := northPoleImpulse
    let s := -(H e u)/actualAllHeightPoleRow x y c 0
    actualAllHeightPoleRow x y c 0≠0 →
      measuredCutEndReducedDiagonal x y c a b d z q=H (e+s•u) (e+s•u)/2 := by
  let R := actualAllHeightPoleRow x y c 0
  let H := actualHeightHessian c a (heightRegistration x y)
  let e := measuredCutEndVariation b d (if d then y else x) z q
  let u := northPoleImpulse
  let s := -(H e u)/R
  change R≠0 → measuredCutEndReducedDiagonal x y c a b d z q=H (e+s•u) (e+s•u)/2
  intro N
  have C := actual_all_height_closed_branch W
  have K : H u u=R := by
    have J : actualHeightControl b 0=u := chron_control_zero (heightMarkSpan b)
    have A : H (actualHeightControl b 0) u=R := by
      change actualHeightHessian c a (heightRegistration x y) (actualHeightControl b 0) u=R
      rw [actual_height_hessian_reads_directional c a _ C B]
      exact exact_actual_all_height_pole_rows W B b c a 0
    simpa only [J] using A
  have S : H u e=H e u := actual_height_hessian_swap c a _ C B _ _
  change (H e e-(H e u)^2/R)/2=H (e+s•u) (e+s•u)/2
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,K,S]
  unfold s
  field_simp [N]
  ring

theorem actual_constraint_phases_agree_on_registered_physical_section
    {x y c : ℝ} (hx : 0<x) (W : x<y) (hc : 0<c)
    (B : ExteriorBranchAt (heightRegistration x y)) (a : RegisteredOpenHinge→ℝ) (b : Bool) (q : ℝ) :
    actualCutConstraintEntrancePhase x y c hx W hc a b 0 q=actualHeightEntrancePhase x y c hx W hc a b q ∧
    actualCutConstraintExitPhase x y c hx W hc a b 0 q=actualHeightExitPhase x y c hx W hc a b q := by
  let H := actualHeightHessian c a (heightRegistration x y)
  let u := northPoleImpulse
  have C := actual_all_height_closed_branch W
  have R (i : Fin 3) : H (actualHeightControl b i) u=actualAllHeightPoleRow x y c i := by
    change actualHeightHessian c a (heightRegistration x y) _ _=_
    rw [actual_height_hessian_reads_directional c a _ C B]
    exact exact_actual_all_height_pole_rows W B b c a i
  unfold actualCutConstraintEntrancePhase actualCutConstraintExitPhase measuredCutEndReducedDiagonal
  rw [measured_cut_endpoint_zero_tip,measured_cut_endpoint_zero_tip]
  simp only [Bool.false_eq_true,↓reduceIte,map_smul,smul_apply,smul_eq_mul]
  change _ = actualHeightEntrancePhase x y c hx W hc a b q ∧ _ =actualHeightExitPhase x y c hx W hc a b q
  have A := R 1
  have D := R 2
  change (q^2/(2*(actualFiniteHeightStep x y c hx W hc).tau)-
    ((x*q)*(x*q*H (actualHeightControl b 1) (actualHeightControl b 1))-
      (x*q*H (actualHeightControl b 1) u)^2/actualAllHeightPoleRow x y c 0)/2 =
        actualHeightEntrancePhase x y c hx W hc a b q) ∧
    (((y*q)*(y*q*H (actualHeightControl b 2) (actualHeightControl b 2))-
      (y*q*H (actualHeightControl b 2) u)^2/actualAllHeightPoleRow x y c 0)/2-
      q^2/(2*(actualFiniteHeightStep x y c hx W hc).tau) =
        actualHeightExitPhase x y c hx W hc a b q)
  rw [A,D]
  unfold actualHeightEntrancePhase actualHeightExitPhase actualHeightInSelf actualHeightOutSelf H
  constructor <;> simp only [div_eq_mul_inv] <;> ring

private theorem measured_end_variation_smooth (b d : Bool) (p q : ℝ) :
    ContDiff ℝ 2 (fun z => measuredCutEndVariation b d p z q) := by
  unfold measuredCutEndVariation
  apply contDiff_const.add
  apply ContDiff.sum
  intro l _
  apply ContDiff.smul_const
  cases l <;> unfold tipDifferential cutTipCovector <;> fun_prop

theorem actual_measured_end_phase_fiber_smooth (x y c : ℝ) (hx : 0<x) (W : x<y) (hc : 0<c)
    (a : RegisteredOpenHinge→ℝ) (b : Bool) (q : ℝ) :
    ContDiff ℝ 2 (fun z => actualCutConstraintEntrancePhase x y c hx W hc a b z q) ∧
    ContDiff ℝ 2 (fun z => actualCutConstraintExitPhase x y c hx W hc a b z q) := by
  have D (d : Bool) : ContDiff ℝ 2 (fun z => measuredCutEndReducedDiagonal x y c a b d z q) := by
    let H := actualHeightHessian c a (heightRegistration x y)
    let e := fun z => measuredCutEndVariation b d (if d then y else x) z q
    have E : ContDiff ℝ 2 e := measured_end_variation_smooth b d _ q
    have h : ContDiff ℝ 2 (fun z => H (e z)) := H.contDiff.comp E
    have A := h.clm_apply E
    have B := h.clm_apply (contDiff_const (c:=northPoleImpulse))
    unfold measuredCutEndReducedDiagonal
    exact (A.sub ((B.pow 2).div_const _)).div_const _
  exact ⟨contDiff_const.sub (D false),(D true).sub contDiff_const⟩

theorem actual_measured_step_four_tip_domain {x y c ħ : ℝ} (hx : 0<x) (W : x<y) (hc : 0<c)
    (hħ : ħ≠0) (a : RegisteredOpenHinge→ℝ) (b : Bool) (ψ : Wave) :
    let G := actualCutConstraintExitPhase x y c hx W hc a b
    let τ := (actualFiniteHeightStep x y c hx W hc).tau
    (∀ i z q, tipConstraint ħ G i (constraintDress ħ G (fun _ q => reducedUnitary ħ τ ψ q)) z q=0) ∧
    ‖reducedUnitary ħ τ ψ‖=‖ψ‖ := by
  exact cut_constraint_step_preserves_joint_kernel_and_norm hħ
    (fun q => (actual_measured_end_phase_fiber_smooth x y c hx W hc a b q).2.of_le (by norm_num)) ψ

#print axioms actual_cut_constraint_end_diagonal_is_measured
#print axioms actual_constraint_phases_agree_on_registered_physical_section
#print axioms actual_measured_step_four_tip_domain
end
end SAQG.Causal.FacetTransport
