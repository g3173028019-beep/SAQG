import Foundation.VectorGaugeOneForm

/-! Local curvature of the vector connection and the *gauged*
Maurer--Cartan identity. The curvature obstruction is kept on the
right-hand side; no claim that the source gauge equation imposes
flatness or erases the WZ boundary contribution. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dM_add {f g : E → Mat3} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (a : E) :
    dM (fun y => f y + g y) x a = dM f x a + dM g x a := by
  change fderiv ℝ (f+g) x a = _
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

theorem vectorAd_differentiable (G : SmoothSU3 E) {f : E → Mat3} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => vectorAd G y (f y)) x :=
  ((G.smooth.differentiable (by decide) x).mul hf).mul
    ((invField_smooth G).differentiable (by decide) x)

theorem rightCurrent_differentiable (G : SmoothSU3 E) (x a : E) :
    DifferentiableAt ℝ (fun y => gaugeRightCurrent G y a) x := by
  simp_rw [gaugeRightCurrent_is_ad]
  exact vectorAd_differentiable G ((current_contDiff_one G a).differentiable (by decide) x)

theorem rightMaurerCartan (G : SmoothSU3 E) (x a b : E) :
    dM (fun y => gaugeRightCurrent G y b) x a - dM (fun y => gaugeRightCurrent G y a) x b =
      comm (gaugeRightCurrent G x a) (gaugeRightCurrent G x b) := by
  simp_rw [gaugeRightCurrent_is_ad]
  rw [vectorAd_derivative G _ x a ((current_contDiff_one G b).differentiable (by decide) x),
    vectorAd_derivative G _ x b ((current_contDiff_one G a).differentiable (by decide) x)]
  change
    (vectorAd G x (dcurrent G x a b) + comm (gaugeRightCurrent G x a) (vectorAd G x (current G x b))) -
      (vectorAd G x (dcurrent G x b a) + comm (gaugeRightCurrent G x b) (vectorAd G x (current G x a))) = _
  simp_rw [gaugeRightCurrent_is_ad]
  rw [comm_swap (vectorAd G x (current G x b)) (vectorAd G x (current G x a)),
    show ∀ (u v w : Mat3), u+w-(v+(-w)) = u-v+w+w by intros; abel,
    ← vectorAd_sub,maurerCartan]
  have hNeg (M : Mat3) : vectorAd G x (-M) = -vectorAd G x M := by unfold vectorAd; noncomm_ring
  rw [hNeg,vectorAd_comm]
  abel

noncomputable def connectionCurvature (A : ChartConnection E) (x a b : E) : Mat3 :=
  dM (fun y => A y b) x a - dM (fun y => A y a) x b + comm (A x a) (A x b)

theorem gaugeConnection_differentiable (G : SmoothSU3 E) (A : ChartConnection E) (x a : E)
    (hA : DifferentiableAt ℝ (fun y => A y a) x) :
    DifferentiableAt ℝ (fun y => gaugeConnection G A y a) x :=
  (vectorAd_differentiable G hA).sub (rightCurrent_differentiable G x a)

theorem curvature_vectorGauge (G : SmoothSU3 E) (A : ChartConnection E) (x a b : E)
    (ha : DifferentiableAt ℝ (fun y => A y a) x)
    (hb : DifferentiableAt ℝ (fun y => A y b) x) :
    connectionCurvature (gaugeConnection G A) x a b =
      vectorAd G x (connectionCurvature A x a b) := by
  unfold connectionCurvature gaugeConnection
  rw [dM_sub (f := fun y => vectorAd G y (A y b)) (g := fun y => gaugeRightCurrent G y b)
    (vectorAd_differentiable G hb) (rightCurrent_differentiable G x b),
    dM_sub (f := fun y => vectorAd G y (A y a)) (g := fun y => gaugeRightCurrent G y a)
      (vectorAd_differentiable G ha) (rightCurrent_differentiable G x a),
    vectorAd_derivative G _ x a hb, vectorAd_derivative G _ x b ha,
    vectorAd_add, vectorAd_sub,vectorAd_comm]
  have h := rightMaurerCartan G x a b
  unfold comm at h ⊢
  rw [sub_eq_iff_eq_add.mp h]
  noncomm_ring

noncomputable def inverseGauge (U : SmoothSU3 E) : SmoothSU3 E where
  field := invField U
  smooth := invField_smooth U
  unitary_det x := by
    let u : Matrix.specialUnitaryGroup (Fin 3) ℂ := ⟨U.field x,U.unitary_det x⟩
    exact (star u).property

theorem inverseGauge_invField (U : SmoothSU3 E) (x : E) :
    invField (inverseGauge U) x = U.field x := by
  change star (star (U.field x)) = _
  exact star_star _

theorem gaugeRightCurrent_inverse (U : SmoothSU3 E) (x a : E) :
    gaugeRightCurrent (inverseGauge U) x a = -current U x a := by
  change dM (invField U) x a * invField (inverseGauge U) x = _
  rw [inverseGauge_invField,inverse_variation,neg_mul,mul_assoc,invField_left,mul_one]

theorem gaugeConnection_inverse (U : SmoothSU3 E) (A : ChartConnection E) :
    gaugeConnection (inverseGauge U) A =
      fun x a => A x a + covariantCurrent A U x a := by
  funext x a
  unfold gaugeConnection vectorAd
  rw [gaugeRightCurrent_inverse,inverseGauge_invField,covariantCurrent_split]
  change invField U x * A x a * U.field x - -current U x a =
    A x a + (current U x a + invField U x * A x a * U.field x - A x a)
  abel

theorem covariantCurrent_differentiable (U : SmoothSU3 E) (A : ChartConnection E) (x a : E)
    (hA : DifferentiableAt ℝ (fun y => A y a) x) :
    DifferentiableAt ℝ (fun y => covariantCurrent A U y a) x := by
  have hg := gaugeConnection_differentiable (inverseGauge U) A x a hA
  have he : (fun y => covariantCurrent A U y a) =
      fun y => gaugeConnection (inverseGauge U) A y a - A y a := by
    rw [gaugeConnection_inverse]
    funext y
    change covariantCurrent A U y a = A y a + covariantCurrent A U y a - A y a
    rw [add_comm (A y a),add_sub_cancel_right]
  rw [he]
  exact hg.sub hA

theorem curvature_add_connection (A B : ChartConnection E) (x a b : E)
    (haa : DifferentiableAt ℝ (fun y => A y a) x) (hab : DifferentiableAt ℝ (fun y => A y b) x)
    (hba : DifferentiableAt ℝ (fun y => B y a) x) (hbb : DifferentiableAt ℝ (fun y => B y b) x) :
    connectionCurvature (fun y v => A y v+B y v) x a b =
      connectionCurvature A x a b + (covD A (fun y => B y b) x a -
        covD A (fun y => B y a) x b + comm (B x a) (B x b)) := by
  unfold connectionCurvature covD
  rw [dM_add hab hbb,dM_add haa hba]
  unfold comm
  noncomm_ring

/-- The local covariant Maurer--Cartan identity: D_A J + J∧J
equals U⁻¹ F_A U−F_A, not zero unless the curvature condition
warrants it. All derivatives here are Fréchet derivatives. -/
theorem covariantMaurerCartan (U : SmoothSU3 E) (A : ChartConnection E) (x a b : E)
    (ha : DifferentiableAt ℝ (fun y => A y a) x)
    (hb : DifferentiableAt ℝ (fun y => A y b) x) :
    covD A (fun y => covariantCurrent A U y b) x a -
      covD A (fun y => covariantCurrent A U y a) x b +
      comm (covariantCurrent A U x a) (covariantCurrent A U x b) =
        invField U x * connectionCurvature A x a b * U.field x - connectionCurvature A x a b := by
  have h := curvature_vectorGauge (inverseGauge U) A x a b ha hb
  rw [gaugeConnection_inverse U A,curvature_add_connection A (fun y v => covariantCurrent A U y v)
    x a b ha hb (covariantCurrent_differentiable U A x a ha)
    (covariantCurrent_differentiable U A x b hb)] at h
  unfold vectorAd at h
  rw [inverseGauge_invField] at h
  change connectionCurvature A x a b + _ =
    invField U x * connectionCurvature A x a b * U.field x at h
  apply eq_sub_iff_add_eq.mpr
  exact (add_comm _ _).trans h

end SAQG.Foundation.WessZumino
