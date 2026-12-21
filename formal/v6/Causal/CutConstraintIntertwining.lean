import Causal.CutConstraintCore
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Pointwise outgoing Ward identity and the exact incoming integration
by parts, for each common gauge direction, with written boundary term.
The reduced kernel K may be the exact positive-interval Fresnel kernel.
No absolute integrability of an undamped Fresnel integral in Q is used. -/
namespace SAQG.Causal
open MeasureTheory Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 300000

def dressedCutKernel (ħ : ℝ) (A B : ConstraintPhase) (K : ℝ→ℝ→ℂ)
    (u : TipDirections) (r : ℝ) (z : TipDirections) (q : ℝ) : ℂ :=
  constraintPhaseUnit ħ B u r*K r q*constraintPhaseUnit ħ (-A) z q

theorem dressed_cut_kernel_outgoing_constraint {ħ : ℝ} (H : ħ≠0) (A B : ConstraintPhase)
    (g : ∀ r, Differentiable ℝ (fun u => B u r)) (K : ℝ→ℝ→ℂ)
    (i : Fin 4) (u z : TipDirections) (q r : ℝ) :
    tipConstraint ħ B i (fun v s => dressedCutKernel ħ A B K v s z q) u r=0 := by
  have E : (fun v s => dressedCutKernel ħ A B K v s z q)=
      constraintDress ħ B (fun _ s => K s q*constraintPhaseUnit ħ (-A) z q) := by
    funext v s
    unfold dressedCutKernel constraintDress
    rw [mul_assoc]
  have Hd : ∀ s, Differentiable ℝ
      (fun _ : TipDirections => K s q*constraintPhaseUnit ħ (-A) z q) :=
    fun s => differentiable_const (K s q*constraintPhaseUnit ħ (-A) z q)
  rw [E, four_tip_constraints_conjugate H g Hd i]
  simp [constraintDress,displacementMomentum,displacementD]

theorem dressed_cut_kernel_incoming_constraint_boundary_term
    {ħ : ℝ} (H : ħ≠0) (A B : ConstraintPhase)
    (g : ∀ q, Differentiable ℝ (fun u => A u q)) (K : ℝ→ℝ→ℂ)
    (f : ConstraintWave) (F : ∀ q, ContDiff ℝ 1 (fun z => f z q))
    (i : Fin 4) (u z : TipDirections) (q r a b : ℝ) :
    let line := fun t : ℝ => z+t•constraintAxis i
    let κ : ℂ := -Complex.I*(ħ:ℂ)
    (∫ t in a..b, dressedCutKernel ħ A B K u r (line t) q*
      tipConstraint ħ A i (constraintDress ħ A f) (line t) q) =
      (constraintPhaseUnit ħ B u r*K r q*κ)*(f (line b) q-f (line a) q) := by
  let line := fun t : ℝ => z+t•constraintAxis i
  let κ : ℂ := -Complex.I*(ħ:ℂ)
  let P := constraintPhaseUnit ħ B u r*K r q
  have FD : ∀ q, Differentiable ℝ (fun z => f z q) := fun q => (F q).differentiable (by norm_num)
  have unit (v : TipDirections) :
      constraintPhaseUnit ħ (-A) v q*constraintPhaseUnit ħ A v q=1 := by
    have L := congrFun (congrFun (constraintDress_neg ħ A (fun _ _ => 1)) v) q
    simpa [constraintDress] using L
  have E (t : ℝ) :
      dressedCutKernel ħ A B K u r (line t) q*tipConstraint ħ A i (constraintDress ħ A f) (line t) q =
        (P*κ)*displacementD i f (line t) q := by
    rw [four_tip_constraints_conjugate H g FD i]
    unfold dressedCutKernel constraintDress displacementMomentum
    change (P*constraintPhaseUnit ħ (-A) (line t) q)*
      (constraintPhaseUnit ħ A (line t) q*(κ*displacementD i f (line t) q))=_
    calc
      _ = (P*κ)*(constraintPhaseUnit ħ (-A) (line t) q*constraintPhaseUnit ħ A (line t) q)*
          displacementD i f (line t) q := by ring
      _ = _ := by rw [unit,mul_one]
  have L (t : ℝ) : HasDerivAt line (constraintAxis i) t := by
    simpa [line] using (((hasDerivAt_id t).smul_const (constraintAxis i)).const_add z)
  have D (t : ℝ) :
      HasDerivAt (fun t => f (line t) q) (displacementD i f (line t) q) t :=
    (FD q (line t)).hasFDerivAt.comp_hasDerivAt t (L t)
  have C := (F q).fderiv_right (m:=0) (by norm_num)
  have J : Continuous (fun t => displacementD i f (line t) q) := by
    have X : Continuous (fun t => fderiv ℝ (fun u => f u q) (line t)) :=
      C.continuous.comp (by unfold line; fun_prop)
    exact X.clm_apply continuous_const
  have FTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => D t)
    (J.intervalIntegrable a b)
  dsimp only
  change (∫ t in a..b, dressedCutKernel ħ A B K u r (line t) q*
      tipConstraint ħ A i (constraintDress ħ A f) (line t) q) =
      (P*κ)*(f (line b) q-f (line a) q)
  simp_rw [E]
  rw [intervalIntegral.integral_const_mul,FTC]

theorem dressed_cut_kernel_intertwines_compact_gauge_test
    {ħ : ℝ} (H : ħ≠0) (A B : ConstraintPhase)
    (g : ∀ q, Differentiable ℝ (fun u => A u q)) (K : ℝ→ℝ→ℂ)
    (f : ConstraintWave) (F : ∀ q, ContDiff ℝ 1 (fun z => f z q))
    (i : Fin 4) (u z : TipDirections) (q r a b : ℝ)
    (A0 : f (z+a•constraintAxis i) q=0) (B0 : f (z+b•constraintAxis i) q=0) :
    (∫ t in a..b, dressedCutKernel ħ A B K u r (z+t•constraintAxis i) q*
      tipConstraint ħ A i (constraintDress ħ A f) (z+t•constraintAxis i) q)=0 := by
  have J := dressed_cut_kernel_incoming_constraint_boundary_term H A B g K f F i u z q r a b
  dsimp only at J
  rw [A0,B0,sub_self,mul_zero] at J
  exact J

#print axioms dressed_cut_kernel_outgoing_constraint
#print axioms dressed_cut_kernel_incoming_constraint_boundary_term
#print axioms dressed_cut_kernel_intertwines_compact_gauge_test
end
end SAQG.Causal
