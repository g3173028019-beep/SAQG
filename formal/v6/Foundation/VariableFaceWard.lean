import Foundation.LocalCompactFieldVariation

/-! Local compact Ward identity when the fixed auxiliary Polyakov
metric is a nonconstant field along the sheet. It may vary in the
tangent directions while being held fixed in the compact variation.
The gradient of the kinetic coefficients is kept in the field source;
freezing the coefficients only at the evaluation point is not an EOM.
The signed topological level remains constant on each smooth owner. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure C1FaceCoefficients (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  form : E → Sym2 ℝ
  tt_smooth : ContDiff ℝ 1 (fun x => (form x).tt)
  ts_smooth : ContDiff ℝ 1 (fun x => (form x).ts)
  ss_smooth : ContDiff ℝ 1 (fun x => (form x).ss)

def C1FaceCoefficients.swap (C : C1FaceCoefficients E) : C1FaceCoefficients E where
  form y := swapFaceCoefficients (C.form y)
  tt_smooth := C.ss_smooth
  ts_smooth := C.ts_smooth
  ss_smooth := C.tt_smooth

theorem covD_variable_smul (A : ChartConnection E) {r : E → ℝ} {f : E → Mat3}
    {x : E} (hr : DifferentiableAt ℝ r x) (hf : DifferentiableAt ℝ f x) (a : E) :
    covD A (fun y => r y • f y) x a = dR r x a • f x + r x • covD A f x a := by
  unfold covD dR dM
  rw [fderiv_fun_smul hr hf]
  change r x • ((fderiv ℝ f x) a) + (fderiv ℝ r x) a • f x + comm (A x a) (r x • f x) = _
  rw [comm_const_smul_noether,smul_add]
  abel

noncomputable def variableFaceMomentum (U : SmoothSU3 E) (A : ChartConnection E)
    (C : C1FaceCoefficients E) (a b : E) : E → Mat3 :=
  fun y => compactKineticMomentum (C.form y) (covariantCurrent A U y a) (covariantCurrent A U y b)

theorem variableFaceMomentum_differentiable (U : SmoothSU3 E) (A : ChartConnection E)
    (C : C1FaceCoefficients E) (x a b : E) (ha : DifferentiableAt ℝ (fun y => A y a) x)
    (hb : DifferentiableAt ℝ (fun y => A y b) x) :
    DifferentiableAt ℝ (variableFaceMomentum U A C a b) x := by
  exact ((C.tt_smooth.differentiable (by decide) x).smul
    (covariantCurrent_differentiable U A x a ha)).add
    ((C.ts_smooth.differentiable (by decide) x).smul (covariantCurrent_differentiable U A x b hb))

noncomputable def variableFaceKineticCovDiv (U : SmoothSU3 E) (A : ChartConnection E)
    (C : C1FaceCoefficients E) (x a b : E) : Mat3 :=
  covD A (variableFaceMomentum U A C a b) x a +
    covD A (variableFaceMomentum U A C.swap b a) x b

noncomputable def variableFaceKineticGradient (U : SmoothSU3 E) (A : ChartConnection E)
    (C : C1FaceCoefficients E) (x a b : E) : Mat3 :=
  (dR (fun y => (C.form y).tt) x a + dR (fun y => (C.form y).ts) x b) •
    covariantCurrent A U x a +
  (dR (fun y => (C.form y).ts) x a + dR (fun y => (C.form y).ss) x b) •
    covariantCurrent A U x b

theorem variableFaceMomentum_covD_expands (U : SmoothSU3 E) (A : ChartConnection E)
    (C : C1FaceCoefficients E) (x a b d : E) (ha : DifferentiableAt ℝ (fun y => A y a) x)
    (hb : DifferentiableAt ℝ (fun y => A y b) x) :
    covD A (variableFaceMomentum U A C a b) x d =
      covD A (faceMomentumAlong U A (C.form x) a b) x d +
        dR (fun y => (C.form y).tt) x d • covariantCurrent A U x a +
        dR (fun y => (C.form y).ts) x d • covariantCurrent A U x b := by
  let f := fun y => covariantCurrent A U y a
  let g := fun y => covariantCurrent A U y b
  let r := fun y => (C.form y).tt
  let s := fun y => (C.form y).ts
  have hF : DifferentiableAt ℝ f x := covariantCurrent_differentiable U A x a ha
  have hG : DifferentiableAt ℝ g x := covariantCurrent_differentiable U A x b hb
  have hR : DifferentiableAt ℝ r x := C.tt_smooth.differentiable (by decide) x
  have hS : DifferentiableAt ℝ s x := C.ts_smooth.differentiable (by decide) x
  have hq : DifferentiableAt ℝ (fun y => r y • f y) x := hR.smul hF
  have hq' : DifferentiableAt ℝ (fun y => s y • g y) x := hS.smul hG
  have hs : DifferentiableAt ℝ (fun y => r x • f y) x := hF.const_smul (r x)
  have hs' : DifferentiableAt ℝ (fun y => s x • g y) x := hG.const_smul (s x)
  change covD A (fun y => r y • f y+s y • g y) x d =
    covD A (fun y => r x • f y+s x • g y) x d + dR r x d • f x + dR s x d • g x
  rw [covD_add A hq hq' d,covD_add A hs hs' d,
    covD_variable_smul A hR hF d,covD_variable_smul A hS hG d,
    covD_const_smul A (r x) hF d,covD_const_smul A (s x) hG d]
  abel

theorem variableFaceKineticCovDiv_expands (U : SmoothSU3 E) (A : ChartConnection E)
    (C : C1FaceCoefficients E) (x a b : E) (ha : DifferentiableAt ℝ (fun y => A y a) x)
    (hb : DifferentiableAt ℝ (fun y => A y b) x) :
    variableFaceKineticCovDiv U A C x a b =
      faceKineticCovDiv U A (C.form x) x a b + variableFaceKineticGradient U A C x a b := by
  unfold variableFaceKineticCovDiv
  rw [variableFaceMomentum_covD_expands U A C x a b a ha hb,
    variableFaceMomentum_covD_expands U A C.swap x b a b hb ha]
  simp only [variableFaceKineticGradient,faceKineticCovDiv,C1FaceCoefficients.swap,swapFaceCoefficients,add_smul]
  abel

noncomputable def variableKineticFaceCharge (U : SmoothSU3 E) (A : ChartConnection E)
    (C : C1FaceCoefficients E) (a b : E) : E → Mat3 :=
  fun y => kineticFaceCharge U A (C.form y) a b y

theorem variableKineticFaceCharge_differentiable (U : SmoothSU3 E) (A : ChartConnection E)
    (C : C1FaceCoefficients E) (x a b : E) (ha : DifferentiableAt ℝ (fun y => A y a) x)
    (hb : DifferentiableAt ℝ (fun y => A y b) x) :
    DifferentiableAt ℝ (variableKineticFaceCharge U A C a b) x := by
  let hP := variableFaceMomentum_differentiable U A C x a b ha hb
  exact (vectorAd_differentiable U hP).sub hP

theorem variableFaceKineticSource_divergence (U : SmoothSU3 E) (A : ChartConnection E)
    (C : C1FaceCoefficients E) (x a b : E) (ha : DifferentiableAt ℝ (fun y => A y a) x)
    (hb : DifferentiableAt ℝ (fun y => A y b) x) :
    covD A (variableKineticFaceCharge U A C a b) x a +
      covD A (variableKineticFaceCharge U A C.swap b a) x b =
        vectorAd U x (variableFaceKineticCovDiv U A C x a b) -
          variableFaceKineticCovDiv U A C x a b := by
  change covD A (fun y => vectorAd U y (variableFaceMomentum U A C a b y) -
      variableFaceMomentum U A C a b y) x a +
    covD A (fun y => vectorAd U y (variableFaceMomentum U A C.swap b a y) -
      variableFaceMomentum U A C.swap b a y) x b = _
  rw [covD_ad_difference _ _ _ _ _ (variableFaceMomentum_differentiable U A C x a b ha hb),
    covD_ad_difference _ _ _ _ _ (variableFaceMomentum_differentiable U A C.swap x b a hb ha)]
  unfold variableFaceKineticCovDiv
  rw [vectorAd_add]
  have h (y : E) : variableFaceMomentum U A C.swap b a y =
      compactKineticMomentum (swapFaceCoefficients (C.form y))
        (covariantCurrent A U y b) (covariantCurrent A U y a) := rfl
  have he : vectorAd U x (comm (covariantCurrent A U x a) (variableFaceMomentum U A C a b x)) +
      vectorAd U x (comm (covariantCurrent A U x b) (variableFaceMomentum U A C.swap b a x)) = 0 := by
    rw [← vectorAd_add,h]
    change vectorAd U x (comm (covariantCurrent A U x a)
      (compactKineticMomentum (C.form x) (covariantCurrent A U x a) (covariantCurrent A U x b)) +
      comm (covariantCurrent A U x b)
        (compactKineticMomentum (swapFaceCoefficients (C.form x))
          (covariantCurrent A U x b) (covariantCurrent A U x a))) = 0
    rw [kineticSymmetry_comm_cancel]
    simp [vectorAd]
  linear_combination (norm := abel) he

noncomputable def variableLocalFaceCharge (U : SmoothSU3 E) (A : ChartConnection E)
    (C : C1FaceCoefficients E) (w : ℝ) (a b : E) : E → Mat3 :=
  fun y => variableKineticFaceCharge U A C a b y + (3*w) • compensatorConnectionCurrent U A y b

noncomputable def variableCompactFieldCoefficient (U : SmoothSU3 E) (A : ChartConnection E)
    (C : C1FaceCoefficients E) (w : ℝ) (x a b : E) : Mat3 :=
  -(variableFaceKineticCovDiv U A C x a b + (3*w) • faceWZFieldCore U A x a b)

theorem variableLocalFace_timeConnection_source (U : SmoothSU3 E) (A H : ChartConnection E)
    (C : C1FaceCoefficients E) (w : ℝ) (a b x : E) (h : H x b = 0) :
    HasDerivAt (fun s : ℝ => localFaceConnectionDensity U (affineConnection A H s) (C.form x) w a b x)
      (cutTracePair (variableLocalFaceCharge U A C w a b x) (H x a)) 0 :=
  localFaceCharge_hasDerivAt U A H (C.form x) w a b x h

theorem variableLocalConnectionWard_identity (U : SmoothSU3 E) (A : ChartConnection E)
    (C : C1FaceCoefficients E) (w : ℝ) (x a b : E)
    (ha : DifferentiableAt ℝ (fun y => A y a) x) (hb : DifferentiableAt ℝ (fun y => A y b) x) :
    covD A (variableLocalFaceCharge U A C w a b) x a +
      covD A (variableLocalFaceCharge U A C.swap (-w) b a) x b +
      vectorAd U x (variableCompactFieldCoefficient U A C w x a b) -
      variableCompactFieldCoefficient U A C w x a b = 0 := by
  have hK := variableKineticFaceCharge_differentiable U A C x a b ha hb
  have hK' := variableKineticFaceCharge_differentiable U A C.swap x b a hb ha
  have hSa := compensatorCurrent_differentiable U A x a ha
  have hSb := compensatorCurrent_differentiable U A x b hb
  unfold variableLocalFaceCharge
  rw [covD_add A (f := variableKineticFaceCharge U A C a b)
      (g := fun y => (3*w) • compensatorConnectionCurrent U A y b)
      hK (hSb.const_smul (3*w)) a,
    covD_add A (f := variableKineticFaceCharge U A C.swap b a)
      (g := fun y => (3*(-w)) • compensatorConnectionCurrent U A y a)
      hK' (hSa.const_smul (3*(-w))) b,
    covD_const_smul _ _ hSb,covD_const_smul _ _ hSa,mul_neg,neg_smul]
  unfold variableCompactFieldCoefficient
  rw [vectorAd_neg,vectorAd_add,vectorAd_smul]
  have hk := variableFaceKineticSource_divergence U A C x a b ha hb
  have hw := faceWZSource_divergence U A x a b ha hb
  have hscaled := congrArg (fun z : Mat3 => (3*w) • z) hw
  simp only [smul_sub] at hscaled
  linear_combination (norm := abel) hk+hscaled

end SAQG.Foundation.WessZumino
