import Foundation.LocalNoether

/-! Identifies the field coefficient in the local Ward identity
from the *actual* WZ first-variation face density plus the gauge
compensator. The residual tangential exact derivative is explicit;
discarding it at a seam would require extra corner/boundary data.
The connection is fixed in the chosen variation direction. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pwTracePair_add_left (P Q R : Mat3) :
    pwTracePair (P+Q) R = pwTracePair P R + pwTracePair Q R := by
  simp only [pwTracePair,add_mul,Matrix.trace_add]

theorem pwTracePair_add_right (P Q R : Mat3) :
    pwTracePair P (Q+R) = pwTracePair P Q + pwTracePair P R := by
  simp only [pwTracePair,mul_add,Matrix.trace_add]

theorem pwTracePair_comm_noether (P Q : Mat3) :
    pwTracePair P Q = pwTracePair Q P := Matrix.trace_mul_comm _ _

theorem pwTracePair_ad_invariant (U : SmoothSU3 E) (x : E) (P Q : Mat3) :
    pwTracePair (vectorAd U x P) (vectorAd U x Q) = pwTracePair P Q := by
  unfold pwTracePair
  rw [← vectorAd_mul,vectorAd_trace]

theorem pwTracePair_moveAd (U : SmoothSU3 E) (x : E) (P Q : Mat3) :
    pwTracePair P (vectorAd U x Q) =
      pwTracePair (vectorAd (inverseGauge U) x P) Q := by
  rw [← pwTracePair_ad_invariant (inverseGauge U) x P,vectorAd_inverse_cancel']

theorem dM_inverseAd (U : SmoothSU3 E) {f : E → Mat3} {x : E}
    (hf : DifferentiableAt ℝ f x) (v : E) :
    dM (fun y => vectorAd (inverseGauge U) y (f y)) x v =
      vectorAd (inverseGauge U) x (dM f x v) -
        comm (current U x v) (vectorAd (inverseGauge U) x (f x)) := by
  rw [vectorAd_derivative _ f x v hf,gaugeRightCurrent_inverse]
  unfold comm
  noncomm_ring

theorem rightCurrent_variation_is_ad (U : SmoothSU3 E) (x a v : E) :
    dM (fun y => gaugeRightCurrent U y a) x v =
      vectorAd U x (dcurrent U x a v) := by
  simp_rw [gaugeRightCurrent_is_ad]
  rw [vectorAd_derivative _ _ x v ((current_contDiff_one U a).differentiable (by decide) x)]
  change vectorAd U x (dcurrent U x v a) +
    comm (gaugeRightCurrent U x v) (vectorAd U x (current U x a)) = _
  rw [current_variation U x v a,vectorAd_add,vectorAd_comm,gaugeRightCurrent_is_ad U x v,
    comm_swap (vectorAd U x (current U x v)) (vectorAd U x (current U x a))]
  abel

noncomputable def faceCompensatorPiece (U : SmoothSU3 E) (A : ChartConnection E)
    (a x : E) : Mat3 :=
  current U x a + gaugeRightCurrent U x a + vectorAd (inverseGauge U) x (A x a)

noncomputable def faceCompensatorN (U : SmoothSU3 E) (A : ChartConnection E)
    (a x : E) : Mat3 := A x a + vectorAd (inverseGauge U) x (A x a)

noncomputable def faceWZCornerOneForm (U : SmoothSU3 E) (A : ChartConnection E)
    (v a x : E) : ℂ := pwTracePair (faceCompensatorN U A a x) (current U x v)

noncomputable def faceWZCornerExterior (U : SmoothSU3 E) (A : ChartConnection E)
    (v a b x : E) : ℂ :=
  dC (faceWZCornerOneForm U A v b) x a - dC (faceWZCornerOneForm U A v a) x b

theorem faceCompensatorPiece_diff (U : SmoothSU3 E) (A : ChartConnection E) (x a : E)
    (ha : DifferentiableAt ℝ (fun y => A y a) x) :
    DifferentiableAt ℝ (faceCompensatorPiece U A a) x :=
  (((current_contDiff_one U a).differentiable (by decide) x).add
    (rightCurrent_differentiable U x a)).add (vectorAd_differentiable (inverseGauge U) ha)

theorem faceCompensatorN_diff (U : SmoothSU3 E) (A : ChartConnection E) (x a : E)
    (ha : DifferentiableAt ℝ (fun y => A y a) x) :
    DifferentiableAt ℝ (faceCompensatorN U A a) x :=
  ha.add (vectorAd_differentiable (inverseGauge U) ha)

theorem faceCompensatorPiece_variation (U : SmoothSU3 E) (A : ChartConnection E) (x a v : E)
    (ha : DifferentiableAt ℝ (fun y => A y a) x) (hfix : dM (fun y => A y a) x v = 0) :
    dM (faceCompensatorPiece U A a) x v =
      dcurrent U x a v + vectorAd U x (dcurrent U x a v) +
        comm (current U x a+vectorAd (inverseGauge U) x (A x a)) (current U x v) := by
  let hL := (current_contDiff_one U a).differentiable (by decide) x
  let hR := rightCurrent_differentiable U x a
  let hM := vectorAd_differentiable (inverseGauge U) ha
  unfold faceCompensatorPiece
  rw [dM_add (f := fun y => current U y a + gaugeRightCurrent U y a)
    (g := fun y => vectorAd (inverseGauge U) y (A y a)) (hL.add hR) hM,
    dM_add hL hR,rightCurrent_variation_is_ad,
    dM_inverseAd U ha,hfix]
  rw [show dM (fun y => current U y a) x v = dcurrent U x v a by rfl,
    current_variation U x v a]
  simp only [vectorAd,mul_zero,zero_mul,zero_sub,comm,add_mul,mul_add]
  noncomm_ring

theorem gaugeBoundaryCompensator_in_pieces (U : SmoothSU3 E) (A : ChartConnection E) (a b : E) :
    gaugeBoundaryCompensator U A a b =
      fun x => pwTracePair (A x a) (faceCompensatorPiece U A b x) -
        pwTracePair (A x b) (faceCompensatorPiece U A a x) := by
  funext x
  simp only [gaugeBoundaryCompensator,wedgeTrace,adDirections,Pi.add_apply,faceCompensatorPiece,
    pwTracePair_add_right]
  ring

theorem compensator_trace_derivative (U : SmoothSU3 E) (A : ChartConnection E) (x p q v : E)
    (hp : DifferentiableAt ℝ (fun y => A y p) x) (hq : DifferentiableAt ℝ (fun y => A y q) x)
    (hfix : dM (fun y => A y p) x v = 0) (hfixq : dM (fun y => A y q) x v = 0) :
    dC (fun y => pwTracePair (A y p) (faceCompensatorPiece U A q y)) x v =
      pwTracePair (faceCompensatorN U A p x) (dcurrent U x q v) +
        pwTracePair (comm (A x p) (current U x q + vectorAd (inverseGauge U) x (A x q)))
          (current U x v) := by
  rw [pwPair_derivative hp (faceCompensatorPiece_diff U A x q hq),
    faceCompensatorPiece_variation U A x q v hq hfixq,hfix]
  simp only [pwTracePair_add_right,pwTracePair_moveAd,faceCompensatorN,pwTracePair_add_left,
    show ∀ P : Mat3, pwTracePair 0 P = 0 by intro P; simp [pwTracePair]]
  unfold pwTracePair
  rw [trace_comm_move (A x p)]
  ring

theorem cornerOneForm_derivative (U : SmoothSU3 E) (A : ChartConnection E) (x p q v : E)
    (hp : DifferentiableAt ℝ (fun y => A y p) x) :
    dC (faceWZCornerOneForm U A v p) x q =
      pwTracePair (faceCompensatorN U A p x) (dcurrent U x q v) +
        pwTracePair (dM (faceCompensatorN U A p) x q) (current U x v) :=
  pwPair_derivative (faceCompensatorN_diff U A x p hp)
    ((current_contDiff_one U v).differentiable (by decide) x) q

noncomputable def connectionCompensatorFieldCoeff (U : SmoothSU3 E) (A : ChartConnection E)
    (x a b : E) : Mat3 :=
  dM (faceCompensatorN U A b) x a - dM (faceCompensatorN U A a) x b +
    comm (A x a) (current U x b + vectorAd (inverseGauge U) x (A x b)) -
    comm (A x b) (current U x a + vectorAd (inverseGauge U) x (A x a))

theorem gaugeBoundaryCompensator_field_variation (U : SmoothSU3 E) (A : ChartConnection E)
    (x v a b : E) (ha : DifferentiableAt ℝ (fun y => A y a) x)
    (hb : DifferentiableAt ℝ (fun y => A y b) x)
    (hfixa : dM (fun y => A y a) x v = 0) (hfixb : dM (fun y => A y b) x v = 0) :
    dC (gaugeBoundaryCompensator U A a b) x v + faceWZCornerExterior U A v a b x =
      pwTracePair (connectionCompensatorFieldCoeff U A x a b) (current U x v) := by
  rw [gaugeBoundaryCompensator_in_pieces]
  have hD (p q : E) (hp : DifferentiableAt ℝ (fun y => A y p) x)
      (hq : DifferentiableAt ℝ (fun y => A y q) x) :
      DifferentiableAt ℝ (fun y => pwTracePair (A y p) (faceCompensatorPiece U A q y)) x :=
    traceCLM.differentiableAt.comp x (hp.mul (faceCompensatorPiece_diff U A x q hq))
  rw [dC_sub (hD a b ha hb) (hD b a hb ha),
    compensator_trace_derivative U A x a b v ha hb hfixa hfixb,
    compensator_trace_derivative U A x b a v hb ha hfixb hfixa]
  unfold faceWZCornerExterior connectionCompensatorFieldCoeff
  rw [cornerOneForm_derivative U A x b a v hb,cornerOneForm_derivative U A x a b v ha]
  simp only [pwTracePair_sub_left,pwTracePair_add_left]
  ring

theorem connectionCompensatorFieldCoeff_exact (U : SmoothSU3 E) (A : ChartConnection E)
    (x a b : E) (ha : DifferentiableAt ℝ (fun y => A y a) x)
    (hb : DifferentiableAt ℝ (fun y => A y b) x) :
    connectionCompensatorFieldCoeff U A x a b =
      comm (current U x a) (current U x b) - faceWZFieldCore U A x a b := by
  have h p : invField U x * A x p * U.field x = vectorAd (inverseGauge U) x (A x p) := by
    unfold vectorAd
    rw [inverseGauge_invField]
    rfl
  unfold connectionCompensatorFieldCoeff faceCompensatorN faceWZFieldCore connectionCurvature
  rw [dM_add hb (vectorAd_differentiable (inverseGauge U) hb),
    dM_add ha (vectorAd_differentiable (inverseGauge U) ha),
    dM_inverseAd U hb,dM_inverseAd U ha,covariantCurrent_split,covariantCurrent_split,h,h,
    vectorAd_add,vectorAd_sub,vectorAd_comm]
  unfold comm
  noncomm_ring

/-- This is the actual boxed WZ material variation density
(checked WessZuminoVariation at the oriented face) minus the
derivative of three times the actual A-compensator. The corner
term is **not** assumed to vanish. -/
theorem localGaugedWZ_face_field_variation (U : SmoothSU3 E) (A : ChartConnection E)
    (x v a b : E) (ha : DifferentiableAt ℝ (fun y => A y a) x)
    (hb : DifferentiableAt ℝ (fun y => A y b) x)
    (hfixa : dM (fun y => A y a) x v = 0) (hfixb : dM (fun y => A y b) x v = 0) :
    3 * cartanDensity U v a b x - 3 * dC (gaugeBoundaryCompensator U A a b) x v =
      3 * pwTracePair (faceWZFieldCore U A x a b) (current U x v) +
        3 * faceWZCornerExterior U A v a b x := by
  have h := gaugeBoundaryCompensator_field_variation U A x v a b ha hb hfixa hfixb
  rw [connectionCompensatorFieldCoeff_exact U A x a b ha hb,pwTracePair_sub_left,
    pwTracePair_comm_left] at h
  change dC (gaugeBoundaryCompensator U A a b) x v + faceWZCornerExterior U A v a b x =
    cartanDensity U v a b x - pwTracePair (faceWZFieldCore U A x a b) (current U x v) at h
  linear_combination -3*h

end SAQG.Foundation.WessZumino
