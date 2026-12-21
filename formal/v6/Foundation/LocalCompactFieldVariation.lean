import Foundation.LocalWZFieldVariation

/-! The same local Ward-identity field coefficient is the genuine
first-variation coefficient of kinetic plus vector-gauged WZ,
modulo explicitly retained tangential derivatives. The connection
is fixed in the variation direction, the auxiliary metric and
trace normalization are fixed, and no constraint propagation is
asserted. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def dR (f : E → ℝ) (x a : E) : ℝ := fderiv ℝ f x a

theorem dR_add {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (a : E) :
    dR (fun y => f y+g y) x a = dR f x a+dR g x a := by
  change fderiv ℝ (f+g) x a = _
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

theorem dR_const_mul (r : ℝ) {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (a : E) :
    dR (fun y => r*f y) x a = r*dR f x a := by
  unfold dR
  rw [(hf.hasFDerivAt.const_mul r).fderiv]
  rfl

theorem cutTracePair_diff {f g : E → Mat3} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => cutTracePair (f y) (g y)) x :=
  (Complex.reCLM.differentiableAt.comp x (traceCLM.differentiableAt.comp x (hf.mul hg))).neg

theorem cutTracePair_derivative {f g : E → Mat3} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    dR (fun y => cutTracePair (f y) (g y)) x v =
      cutTracePair (f x) (dM g x v) + cutTracePair (dM f x v) (g x) := by
  let L : ℂ →L[ℝ] ℝ := -Complex.reCLM
  have hP : DifferentiableAt ℝ (fun y => pwTracePair (f y) (g y)) x :=
    traceCLM.differentiableAt.comp x (hf.mul hg)
  change fderiv ℝ (L ∘ fun y => pwTracePair (f y) (g y)) x v = _
  rw [(L.hasFDerivAt.comp x hP.hasFDerivAt).fderiv]
  change -(dC (fun y => pwTracePair (f y) (g y)) x v).re = _
  rw [pwPair_derivative hf hg]
  simp only [cutTracePair,pwTracePair,Complex.add_re,neg_add_rev]
  ring

theorem cutTracePair_comm_move (P Q R : Mat3) :
    cutTracePair (comm P Q) R = cutTracePair P (comm Q R) := by
  unfold cutTracePair
  rw [trace_comm_move]

theorem cutTracePair_neg_left (P Q : Mat3) :
    cutTracePair (-P) Q = -cutTracePair P Q := by
  simp [cutTracePair]

theorem cutTracePair_covD_product (A : ChartConnection E) {f g : E → Mat3} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    dR (fun y => cutTracePair (f y) (g y)) x v =
      cutTracePair (f x) (covD A g x v) + cutTracePair (covD A f x v) (g x) := by
  rw [cutTracePair_derivative hf hg]
  unfold covD
  simp only [cutTracePair_add_left,cutTracePair_add_right]
  rw [← cutTracePair_comm_move,comm_swap (f x) (A x v),cutTracePair_neg_left]
  ring

theorem covariantCurrent_field_variation (U : SmoothSU3 E) (A : ChartConnection E)
    (x a v : E) (ha : DifferentiableAt ℝ (fun y => A y a) x)
    (hfix : dM (fun y => A y a) x v = 0) :
    dM (fun y => covariantCurrent A U y a) x v =
      covD A (fun y => current U y v) x a +
        comm (covariantCurrent A U x a) (current U x v) := by
  have h (y : E) : invField U y * A y a * U.field y = vectorAd (inverseGauge U) y (A y a) := by
    unfold vectorAd
    rw [inverseGauge_invField]
    rfl
  simp_rw [covariantCurrent_split,h]
  let hj := (current_contDiff_one U a).differentiable (by decide) x
  let hM := vectorAd_differentiable (inverseGauge U) ha
  rw [dM_sub (f := fun y => current U y a + vectorAd (inverseGauge U) y (A y a))
    (g := fun y => A y a) (hj.add hM) ha,dM_add hj hM,dM_inverseAd U ha,hfix]
  rw [show dM (fun y => current U y a) x v = dcurrent U x v a by rfl,
    current_variation U x v a]
  unfold covD
  change _ = dcurrent U x a v + comm (A x a) (current U x v) +
    comm (current U x a + vectorAd (inverseGauge U) x (A x a) - A x a) (current U x v)
  simp only [comm,vectorAd,mul_zero,zero_mul,zero_sub,sub_zero]
  noncomm_ring

theorem compactKineticDensity_derivative (c : Sym2 ℝ) {f g : E → Mat3} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    dR (fun y => compactKineticDensity c (f y) (g y)) x v =
      cutTracePair (compactKineticMomentum c (f x) (g x)) (dM f x v) +
      cutTracePair (compactKineticMomentum (swapFaceCoefficients c) (g x) (f x)) (dM g x v) := by
  let ff := cutTracePair_diff hf hf
  let fg := cutTracePair_diff hf hg
  let gg := cutTracePair_diff hg hg
  let F := fun y => c.tt*cutTracePair (f y) (f y)
  let G := fun y => (2*c.ts)*cutTracePair (f y) (g y)
  let H := fun y => c.ss*cutTracePair (g y) (g y)
  have hF : DifferentiableAt ℝ F x := ff.const_mul c.tt
  have hG : DifferentiableAt ℝ G x := fg.const_mul (2*c.ts)
  have hH : DifferentiableAt ℝ H x := gg.const_mul c.ss
  have he : (fun y => compactKineticDensity c (f y) (g y)) =
      fun y => (1/2 : ℝ)*(F y+G y+H y) := by
    funext y
    unfold compactKineticDensity F G H
    ring
  rw [he,dR_const_mul (f := fun y => F y+G y+H y) _ ((hF.add hG).add hH),
    dR_add (f := fun y => F y+G y) (g := H) (hF.add hG) hH,dR_add hF hG]
  unfold F G H
  rw [dR_const_mul _ ff,dR_const_mul _ fg,dR_const_mul _ gg,
    cutTracePair_derivative hf hf,cutTracePair_derivative hf hg,cutTracePair_derivative hg hg]
  simp only [compactKineticMomentum,swapFaceCoefficients,cutTracePair_add_left,cutTracePair_smul_left]
  rw [cutTracePair_comm (dM f x v) (f x),cutTracePair_comm (dM f x v) (g x),
    cutTracePair_comm (dM g x v) (g x)]
  ring

noncomputable def localKineticFieldTangentDivergence (U : SmoothSU3 E) (A : ChartConnection E)
    (c : Sym2 ℝ) (x v a b : E) : ℝ :=
  dR (fun y => cutTracePair (faceMomentumAlong U A c a b y) (current U y v)) x a +
    dR (fun y => cutTracePair (faceMomentumAlong U A (swapFaceCoefficients c) b a y) (current U y v)) x b

theorem localKinetic_field_variation (U : SmoothSU3 E) (A : ChartConnection E) (c : Sym2 ℝ)
    (x v a b : E) (ha : DifferentiableAt ℝ (fun y => A y a) x)
    (hb : DifferentiableAt ℝ (fun y => A y b) x)
    (hfixa : dM (fun y => A y a) x v = 0) (hfixb : dM (fun y => A y b) x v = 0) :
    dR (fun y => compactKineticDensity c (covariantCurrent A U y a) (covariantCurrent A U y b)) x v =
      cutTracePair (-faceKineticCovDiv U A c x a b) (current U x v) +
        localKineticFieldTangentDivergence U A c x v a b := by
  have haJ := covariantCurrent_differentiable U A x a ha
  have hbJ := covariantCurrent_differentiable U A x b hb
  have hη := (current_contDiff_one U v).differentiable (by decide) x
  rw [compactKineticDensity_derivative c haJ hbJ,
    covariantCurrent_field_variation U A x a v ha hfixa,
    covariantCurrent_field_variation U A x b v hb hfixb]
  unfold localKineticFieldTangentDivergence faceKineticCovDiv
  rw [cutTracePair_covD_product A (faceMomentumAlong_differentiable U A c x a b ha hb) hη,
    cutTracePair_covD_product A (faceMomentumAlong_differentiable U A (swapFaceCoefficients c) x b a hb ha) hη]
  simp only [faceMomentumAlong,cutTracePair_add_right,cutTracePair_neg_left,cutTracePair_add_left,
    ← cutTracePair_comm_move]
  have h := kineticSymmetry_comm_cancel c (covariantCurrent A U x a) (covariantCurrent A U x b)
  have h' := congrArg (fun z : Mat3 => cutTracePair z (current U x v)) h
  simp only [comm_swap (compactKineticMomentum c _ _) (covariantCurrent A U x a),
    comm_swap (compactKineticMomentum (swapFaceCoefficients c) _ _) (covariantCurrent A U x b),
    cutTracePair_neg_left]
  have hz : cutTracePair (0 : Mat3) (current U x v) = 0 := by simp [cutTracePair]
  simp only [cutTracePair_add_left,hz] at h'
  linear_combination -h'

/-- The actual local compact-field variation coefficient appearing in
the off-shell Ward identity, retaining both the kinetic divergence
and the WZ corner exact derivative. The normalization w is signed.
This is not an assertion that any corner term or matching data vanish. -/
theorem localCompact_field_variation (U : SmoothSU3 E) (A : ChartConnection E) (c : Sym2 ℝ) (w : ℝ)
    (x v a b : E) (ha : DifferentiableAt ℝ (fun y => A y a) x)
    (hb : DifferentiableAt ℝ (fun y => A y b) x)
    (hfixa : dM (fun y => A y a) x v = 0) (hfixb : dM (fun y => A y b) x v = 0) :
    dR (fun y => compactKineticDensity c (covariantCurrent A U y a) (covariantCurrent A U y b)) x v +
      w * (3 * cartanDensity U v a b x - 3 * dC (gaugeBoundaryCompensator U A a b) x v).re =
      cutTracePair (localCompactFieldCoefficient U A c w x a b) (current U x v) +
        localKineticFieldTangentDivergence U A c x v a b + (3*w)*(faceWZCornerExterior U A v a b x).re := by
  rw [localKinetic_field_variation U A c x v a b ha hb hfixa hfixb,
    localGaugedWZ_face_field_variation U A x v a b ha hb hfixa hfixb]
  unfold localCompactFieldCoefficient
  simp only [cutTracePair_neg_left,cutTracePair_add_left,cutTracePair_smul_left]
  unfold cutTracePair pwTracePair
  norm_num [Complex.add_re,Complex.mul_re] <;> ring

end SAQG.Foundation.WessZumino
