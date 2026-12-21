import Gravity.Section11CircleGreen
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Actual periodic inverse of the strictly positive variable-coefficient
operator. It is constructed using a positive massive Green operator
and a strict contraction on bounded continuous periodic functions. -/
open MeasureTheory Set Filter
open scoped NNReal Topology
namespace SAQG.Sections.Gravity.Section11
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

private theorem setIntegral_shift_Iic (f : ℝ → ℝ) (x T : ℝ) :
    (∫ y in Iic (x+T), f y) = ∫ y in Iic x, f (y+T) := by
  have H := (measurePreserving_add_right (volume:Measure ℝ) T).setIntegral_preimage_emb
    (MeasurableEquiv.addRight T).measurableEmbedding f (Iic (x+T))
  have E : ((fun y : ℝ => y+T) ⁻¹' Iic (x+T)) = Iic x := by
    ext y
    simp only [mem_preimage,mem_Iic,add_le_add_iff_right]
  rw [E] at H
  exact H.symm

private theorem setIntegral_shift_Ioi (f : ℝ → ℝ) (x T : ℝ) :
    (∫ y in Ioi (x+T), f y) = ∫ y in Ioi x, f (y+T) := by
  have H := (measurePreserving_add_right (volume:Measure ℝ) T).setIntegral_preimage_emb
    (MeasurableEquiv.addRight T).measurableEmbedding f (Ioi (x+T))
  have E : ((fun y : ℝ => y+T) ⁻¹' Ioi (x+T)) = Ioi x := by
    ext y
    simp only [mem_preimage,mem_Ioi,add_lt_add_iff_right]
  rw [E] at H
  exact H.symm

theorem original_circle_green_preserves_actual_periodicity
    (k : ℝ) (hk : 0<k) (f : BoundedRealLine) (T : ℝ)
    (P : Function.Periodic f T) :
    Function.Periodic (circleGreen k hk f) T := by
  intro x
  change circleGreenValue k f (x+T) = circleGreenValue k f x
  have L :
      circleGreenLeft k f (x+T)=Real.exp (k*T)*circleGreenLeft k f x := by
    unfold circleGreenLeft
    rw [setIntegral_shift_Iic,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [P t,mul_add,Real.exp_add]
    ring
  have R :
      circleGreenRight k f (x+T)=Real.exp (-k*T)*circleGreenRight k f x := by
    unfold circleGreenRight
    rw [setIntegral_shift_Ioi,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [P t,mul_add,Real.exp_add]
    ring
  rw [circleGreenValue,circleGreenValue,L,R]
  congr 1
  simp only [mul_add,Real.exp_add]
  have C : Real.exp (-k*T)*Real.exp (k*T)=1 := by
    rw [← Real.exp_add,show -k*T+k*T=0 by ring,Real.exp_zero]
  linear_combination (Real.exp (-k*x)*circleGreenLeft k f x +
    Real.exp (k*x)*circleGreenRight k f x) * C

private theorem circleGreen_sub (k : ℝ) (hk : 0<k) (f g : BoundedRealLine) :
    circleGreen k hk f-circleGreen k hk g=circleGreen k hk (f-g) := by
  ext x
  change circleGreenValue k f x - circleGreenValue k g x = circleGreenValue k (f-g) x
  have L : circleGreenLeft k (f-g) x=circleGreenLeft k f x-circleGreenLeft k g x := by
    unfold circleGreenLeft
    simp only [sub_apply, mul_sub]
    exact integral_sub (weighted_left_integrable k hk f x) (weighted_left_integrable k hk g x)
  have R : circleGreenRight k (f-g) x=circleGreenRight k f x-circleGreenRight k g x := by
    unfold circleGreenRight
    simp only [sub_apply, mul_sub]
    exact integral_sub (weighted_right_integrable k hk f x) (weighted_right_integrable k hk g x)
  rw [circleGreenValue,circleGreenValue,circleGreenValue,L,R]
  ring

private theorem circleGreen_norm (k : ℝ) (hk : 0<k) (f : BoundedRealLine) :
    ‖circleGreen k hk f‖ ≤ ‖f‖/k^2 :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _

theorem original_variable_positive_circle_poisson (T lo hi : ℝ) (lp : 0<lo)
    (V f : BoundedRealLine) (bound : ∀ x, lo≤V x ∧ V x≤hi)
    (VP : Function.Periodic V T) (FP : Function.Periodic f T) :
    ∃ u : BoundedRealLine, Function.Periodic u T ∧
      ContDiff ℝ 2 u ∧ ∀ x, -(deriv (deriv u) x)+V x*u x=f x := by
  have h : lo≤hi := (bound 0).1.trans (bound 0).2
  have hp : 0<hi := lp.trans_le h
  let k := Real.sqrt hi
  have kp : 0<k := Real.sqrt_pos.2 hp
  have K : k^2=hi := Real.sq_sqrt hp.le
  let C : BoundedRealLine := BoundedContinuousFunction.const ℝ hi - V
  have cpos (x : ℝ) : 0≤C x := sub_nonneg.mpr (bound x).2
  have cNorm : ‖C‖≤hi-lo :=
    (BoundedContinuousFunction.norm_le (sub_nonneg.mpr h)).2 (fun x => by
      rw [Real.norm_of_nonneg (cpos x)]
      exact sub_le_sub_left (bound x).1 hi)
  let step (u : BoundedRealLine) : BoundedRealLine := circleGreen k kp (f+C*u)
  let s := {u : BoundedRealLine | Function.Periodic u T}
  have Sclosed : IsClosed s := by
    have E : s = ⋂ x : ℝ, {u : BoundedRealLine | u (x+T)=u x} := by
      ext u; simp [s,Function.Periodic]
    rw [E]
    exact isClosed_iInter fun x => isClosed_eq (by fun_prop) (by fun_prop)
  have Cper : Function.Periodic C T := fun x => by
    change hi-V (x+T)=hi-V x
    rw [VP x]
  have sMap : MapsTo step s s := by
    intro u pu
    apply original_circle_green_preserves_actual_periodicity
    intro x
    change f (x+T)+C (x+T)*u (x+T)=f x+C x*u x
    rw [FP x,Cper x,pu x]
  let α : ℝ≥0 := Real.toNNReal ((hi-lo)/hi)
  have a0 : 0 ≤ (hi-lo)/hi := div_nonneg (sub_nonneg.mpr h) hp.le
  have aeq : (α:ℝ)=(hi-lo)/hi := Real.coe_toNNReal _ a0
  have A : ContractingWith α (sMap.restrict step s s) := by
    refine ⟨?_,LipschitzWith.of_dist_le_mul ?_⟩
    · exact_mod_cast (show (α:ℝ)<1 by rw [aeq,div_lt_one hp]; linarith)
    · intro x y
      change dist (step x) (step y) ≤ (α:ℝ)*dist (x:BoundedRealLine) y
      rw [dist_eq_norm,dist_eq_norm,aeq]
      change ‖circleGreen k kp (f+C*(x:BoundedRealLine))-
          circleGreen k kp (f+C*(y:BoundedRealLine))‖ ≤ _
      rw [circleGreen_sub,add_sub_add_left_eq_sub,← mul_sub]
      refine (circleGreen_norm k kp _).trans ?_
      rw [K,div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hp.le
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right cNorm (norm_nonneg _))
  obtain ⟨u, per, fixed, _, _⟩ := ContractingWith.exists_fixedPoint' Sclosed.isComplete sMap A
    (x:=0) (by intro x; rfl) (edist_ne_top _ _)
  have eq : circleGreen k kp (f+C*u)=u := fixed
  have H : circleGreenValue k (f+C*u) = (u : ℝ→ℝ) := by
    funext y
    exact congrArg (fun z : BoundedRealLine => z y) eq
  have right (x : ℝ) : -deriv (deriv u) x + k^2*u x=(f+C*u) x := by
    have H' := original_green_inverts_constant_positive_circle_operator k kp (f+C*u) x
    rwa [H] at H'
  have uD : Differentiable ℝ u := by
    intro x
    have HX := (greenValue_first k kp (f+C*u) x).differentiableAt
    rwa [H] at HX
  have uD2 : ContDiff ℝ 2 u := by
    have DD : deriv u = fun x =>
        (-k*Real.exp (-k*x)*circleGreenLeft k (f+C*u) x +
        k*Real.exp (k*x)*circleGreenRight k (f+C*u) x)/(2*k) := by
      funext x
      have H' := (greenValue_first k kp (f+C*u) x).deriv
      rwa [H] at H'
    change ContDiff ℝ (1+1) u
    apply contDiff_succ_iff_deriv.2
    refine ⟨uD,by simp,?_⟩
    apply contDiff_one_iff_deriv.2
    have B (x : ℝ) : HasDerivAt (deriv u) (k^2*u x-(f+C*u) x) x := by
      rw [DD]
      have l := (((hasDerivAt_id x).const_mul (-k)).exp.const_mul (-k)).mul
        (left_derivative k kp (f+C*u) x)
      have r := (((hasDerivAt_id x).const_mul k).exp.const_mul k).mul
        (right_derivative k kp (f+C*u) x)
      have W := ((l.add r).div_const (2*k))
      simp only [id_eq,Pi.add_apply,Pi.mul_apply,mul_one] at W
      refine W.congr_deriv ?_
      have E := right x
      rw [DD,W.deriv] at E
      linarith
    refine ⟨fun x => (B x).differentiableAt,?_⟩
    rw [show deriv (deriv u) = fun x => k^2*u x-(f+C*u) x from
      funext (fun x => (B x).deriv)]
    exact (u.continuous.const_mul _).sub (f+C*u).continuous
  refine ⟨u,per,uD2,?_⟩
  intro x
  have H := right x
  rw [K] at H
  change -deriv (deriv u) x + hi*u x = f x+(hi-V x)*u x at H
  nlinarith

end
end SAQG.Sections.Gravity.Section11

#print axioms SAQG.Sections.Gravity.Section11.original_circle_green_preserves_actual_periodicity
#print axioms SAQG.Sections.Gravity.Section11.original_variable_positive_circle_poisson
