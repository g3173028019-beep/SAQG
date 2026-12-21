import Foundation.VariableFaceWard

/-! Euler coefficient of the genuinely variable-coefficient compact
Polyakov and gauged WZ action. Derivatives of the auxiliary metric
along the two sheet directions remain in the divergence, and a
separate actual coefficient term detects if the metric itself is
varied along the field variation direction. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dR_real_mul {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (a : E) :
    dR (fun y => f y*g y) x a = dR f x a*g x+f x*dR g x a := by
  change fderiv ℝ (f*g) x a = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  change f x * dR g x a + g x * dR f x a = _
  ring

noncomputable def C1FaceCoefficients.direction (C : C1FaceCoefficients E) (x v : E) : Sym2 ℝ :=
  ⟨dR (fun y => (C.form y).tt) x v,dR (fun y => (C.form y).ts) x v,
    dR (fun y => (C.form y).ss) x v⟩

theorem variableKineticDensity_derivative (C : C1FaceCoefficients E) {f g : E → Mat3} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    dR (fun y => compactKineticDensity (C.form y) (f y) (g y)) x v =
      compactKineticDensity (C.direction x v) (f x) (g x) +
      cutTracePair (compactKineticMomentum (C.form x) (f x) (g x)) (dM f x v) +
      cutTracePair (compactKineticMomentum (swapFaceCoefficients (C.form x)) (g x) (f x))
        (dM g x v) := by
  let r := fun y => (C.form y).tt
  let s := fun y => (C.form y).ts
  let t := fun y => (C.form y).ss
  have hr : DifferentiableAt ℝ r x := C.tt_smooth.differentiable (by decide) x
  have hs : DifferentiableAt ℝ s x := C.ts_smooth.differentiable (by decide) x
  have ht : DifferentiableAt ℝ t x := C.ss_smooth.differentiable (by decide) x
  let F := fun y => r y*cutTracePair (f y) (f y)
  let G := fun y => ((2:ℝ)*s y)*cutTracePair (f y) (g y)
  let H := fun y => t y*cutTracePair (g y) (g y)
  have hff := cutTracePair_diff hf hf
  have hfg := cutTracePair_diff hf hg
  have hgg := cutTracePair_diff hg hg
  have hF : DifferentiableAt ℝ F x := hr.mul hff
  have hG : DifferentiableAt ℝ G x := (hs.const_mul 2).mul hfg
  have hH : DifferentiableAt ℝ H x := ht.mul hgg
  have he : (fun y => compactKineticDensity (C.form y) (f y) (g y)) =
      fun y => (1/2:ℝ)*(F y+G y+H y) := by
    funext y
    unfold compactKineticDensity F G H r s t
    ring
  rw [he,dR_const_mul (f := fun y => F y+G y+H y) _ ((hF.add hG).add hH),
    dR_add (f := fun y => F y+G y) (g := H) (hF.add hG) hH,dR_add hF hG]
  unfold F G H
  rw [dR_real_mul hr hff,dR_real_mul (hs.const_mul 2) hfg,dR_real_mul ht hgg,
    dR_const_mul _ hs,cutTracePair_derivative hf hf,cutTracePair_derivative hf hg,
    cutTracePair_derivative hg hg]
  simp only [compactKineticDensity,compactKineticMomentum,C1FaceCoefficients.direction,
    swapFaceCoefficients,cutTracePair_add_left,cutTracePair_smul_left,r,s,t]
  rw [cutTracePair_comm (dM f x v) (f x),cutTracePair_comm (dM f x v) (g x),
    cutTracePair_comm (dM g x v) (g x)]
  ring

noncomputable def variableKineticFieldTangentDivergence (U : SmoothSU3 E) (A : ChartConnection E)
    (C : C1FaceCoefficients E) (x v a b : E) : ℝ :=
  dR (fun y => cutTracePair (variableFaceMomentum U A C a b y) (current U y v)) x a +
    dR (fun y => cutTracePair (variableFaceMomentum U A C.swap b a y) (current U y v)) x b

theorem variableKinetic_field_variation (U : SmoothSU3 E) (A : ChartConnection E)
    (C : C1FaceCoefficients E) (x v a b : E)
    (ha : DifferentiableAt ℝ (fun y => A y a) x) (hb : DifferentiableAt ℝ (fun y => A y b) x)
    (hfixa : dM (fun y => A y a) x v = 0) (hfixb : dM (fun y => A y b) x v = 0) :
    dR (fun y => compactKineticDensity (C.form y) (covariantCurrent A U y a)
      (covariantCurrent A U y b)) x v =
        compactKineticDensity (C.direction x v) (covariantCurrent A U x a)
          (covariantCurrent A U x b) +
        cutTracePair (-variableFaceKineticCovDiv U A C x a b) (current U x v) +
          variableKineticFieldTangentDivergence U A C x v a b := by
  have haJ := covariantCurrent_differentiable U A x a ha
  have hbJ := covariantCurrent_differentiable U A x b hb
  have hη := (current_contDiff_one U v).differentiable (by decide) x
  rw [variableKineticDensity_derivative C haJ hbJ,
    covariantCurrent_field_variation U A x a v ha hfixa,
    covariantCurrent_field_variation U A x b v hb hfixb]
  unfold variableKineticFieldTangentDivergence variableFaceKineticCovDiv
  rw [cutTracePair_covD_product A (variableFaceMomentum_differentiable U A C x a b ha hb) hη,
    cutTracePair_covD_product A (variableFaceMomentum_differentiable U A C.swap x b a hb ha) hη]
  simp only [variableFaceMomentum,C1FaceCoefficients.swap,cutTracePair_add_right,
    cutTracePair_neg_left,cutTracePair_add_left,← cutTracePair_comm_move]
  have h := kineticSymmetry_comm_cancel (C.form x) (covariantCurrent A U x a) (covariantCurrent A U x b)
  have hp := congrArg (fun z : Mat3 => cutTracePair z (current U x v)) h
  simp only [comm_swap (compactKineticMomentum (C.form x) _ _) (covariantCurrent A U x a),
    comm_swap (compactKineticMomentum (swapFaceCoefficients (C.form x)) _ _) (covariantCurrent A U x b),
    cutTracePair_neg_left]
  have hz : cutTracePair (0 : Mat3) (current U x v) = 0 := by simp [cutTracePair]
  simp only [cutTracePair_add_left,hz] at hp
  linear_combination -hp

theorem variableCompact_field_variation (U : SmoothSU3 E) (A : ChartConnection E)
    (C : C1FaceCoefficients E) (w : ℝ) (x v a b : E)
    (ha : DifferentiableAt ℝ (fun y => A y a) x) (hb : DifferentiableAt ℝ (fun y => A y b) x)
    (hfixa : dM (fun y => A y a) x v = 0) (hfixb : dM (fun y => A y b) x v = 0) :
    dR (fun y => compactKineticDensity (C.form y) (covariantCurrent A U y a)
      (covariantCurrent A U y b)) x v +
      w * (3 * cartanDensity U v a b x - 3 * dC (gaugeBoundaryCompensator U A a b) x v).re =
      compactKineticDensity (C.direction x v) (covariantCurrent A U x a)
        (covariantCurrent A U x b) +
      cutTracePair (variableCompactFieldCoefficient U A C w x a b) (current U x v) +
        variableKineticFieldTangentDivergence U A C x v a b +
          (3*w)*(faceWZCornerExterior U A v a b x).re := by
  rw [variableKinetic_field_variation U A C x v a b ha hb hfixa hfixb,
    localGaugedWZ_face_field_variation U A x v a b ha hb hfixa hfixb]
  unfold variableCompactFieldCoefficient
  simp only [cutTracePair_neg_left,cutTracePair_add_left,cutTracePair_smul_left]
  unfold cutTracePair pwTracePair
  norm_num [Complex.add_re,Complex.mul_re] <;> ring

theorem variableLocalConnection_conserved_onShell (U : SmoothSU3 E) (A : ChartConnection E)
    (C : C1FaceCoefficients E) (w : ℝ) (x a b : E)
    (ha : DifferentiableAt ℝ (fun y => A y a) x) (hb : DifferentiableAt ℝ (fun y => A y b) x)
    (he : variableCompactFieldCoefficient U A C w x a b = 0) :
    covD A (variableLocalFaceCharge U A C w a b) x a +
      covD A (variableLocalFaceCharge U A C.swap (-w) b a) x b = 0 := by
  simpa [he,vectorAd] using variableLocalConnectionWard_identity U A C w x a b ha hb

end SAQG.Foundation.WessZumino
