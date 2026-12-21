import Foundation.CutFaceBalance

/-! Off-shell local diagonal Ward identity of the checked compact
Polyakov and vector-gauged WZ face sources. Constant auxiliary
coefficient matrix and normalization on one oriented face; the
connection can be nonflat. The variational identification of the
field coefficient with the WZ first variation is a separate lemma.
No propagation theorem follows without equations/initial data. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def swapFaceCoefficients (c : Sym2 ℝ) : Sym2 ℝ := ⟨c.ss,c.ts,c.tt⟩

theorem wedgeTrace_swap_arguments {ι : Type*} (L R : ι → Mat3) (a b : ι) :
    wedgeTrace L R b a = -wedgeTrace L R a b := by
  unfold wedgeTrace
  ring

theorem gaugeBoundaryCompensator_swap_arguments (U : SmoothSU3 E) (A : ChartConnection E)
    (a b x : E) :
    gaugeBoundaryCompensator U A b a x = -gaugeBoundaryCompensator U A a b x := by
  unfold gaugeBoundaryCompensator
  rw [wedgeTrace_swap_arguments _ _ a b,wedgeTrace_swap_arguments _ _ a b]
  ring

theorem localFaceConnectionDensity_swap (U : SmoothSU3 E) (A : ChartConnection E)
    (c : Sym2 ℝ) (w : ℝ) (a b x : E) :
    localFaceConnectionDensity U A (swapFaceCoefficients c) (-w) b a x =
      localFaceConnectionDensity U A c w a b x := by
  unfold localFaceConnectionDensity compactKineticDensity
  rw [gaugeBoundaryCompensator_swap_arguments,Complex.neg_re,
    cutTracePair_comm (covariantCurrent A U x b) (covariantCurrent A U x a)]
  simp only [swapFaceCoefficients]
  ring

theorem localFace_spatialConnection_source (U : SmoothSU3 E) (A H : ChartConnection E)
    (c : Sym2 ℝ) (w : ℝ) (a b x : E) (ht : H x a = 0) :
    HasDerivAt (fun s : ℝ => localFaceConnectionDensity U (affineConnection A H s) c w a b x)
      (cutTracePair (localFaceCharge U A (swapFaceCoefficients c) (-w) b a x) (H x b)) 0 := by
  have h := localFaceCharge_hasDerivAt U A H (swapFaceCoefficients c) (-w) b a x ht
  simp only [localFaceConnectionDensity_swap] at h
  exact h

theorem dM_const_smul (r : ℝ) {f : E → Mat3} {x : E} (hf : DifferentiableAt ℝ f x) (a : E) :
    dM (fun y => r • f y) x a = r • dM f x a := by
  let L : Mat3 →L[ℝ] Mat3 := r • ContinuousLinearMap.id ℝ Mat3
  change fderiv ℝ (L ∘ f) x a = L (dM f x a)
  rw [(L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  rfl

theorem covD_add (A : ChartConnection E) {f g : E → Mat3} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : E) :
    covD A (fun y => f y + g y) x a = covD A f x a + covD A g x a := by
  unfold covD
  rw [dM_add hf hg]
  unfold comm
  noncomm_ring

theorem covD_sub (A : ChartConnection E) {f g : E → Mat3} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : E) :
    covD A (fun y => f y - g y) x a = covD A f x a - covD A g x a := by
  unfold covD
  rw [dM_sub hf hg]
  unfold comm
  noncomm_ring

theorem covD_const_smul (A : ChartConnection E) (r : ℝ) {f : E → Mat3} {x : E}
    (hf : DifferentiableAt ℝ f x) (a : E) :
    covD A (fun y => r • f y) x a = r • covD A f x a := by
  unfold covD
  rw [dM_const_smul r hf]
  simp only [comm,mul_smul_comm,smul_mul_assoc,smul_add,smul_sub]

theorem vectorAd_covariantCurrent (U : SmoothSU3 E) (A : ChartConnection E) (x a : E) :
    vectorAd U x (covariantCurrent A U x a) =
      gaugeRightCurrent U x a + A x a - vectorAd U x (A x a) := by
  have h : invField U x * A x a * U.field x = vectorAd (inverseGauge U) x (A x a) := by
    unfold vectorAd
    rw [inverseGauge_invField]
    rfl
  rw [covariantCurrent_split,h,vectorAd_sub,vectorAd_add,← gaugeRightCurrent_is_ad,
    vectorAd_inverse_cancel]

theorem covD_ad_same_connection (U : SmoothSU3 E) (A : ChartConnection E)
    (f : E → Mat3) (x a : E) (hf : DifferentiableAt ℝ f x) :
    covD A (fun y => vectorAd U y (f y)) x a =
      vectorAd U x (covD A f x a + comm (covariantCurrent A U x a) (f x)) := by
  have hA : A x a = gaugeConnection U A x a + vectorAd U x (covariantCurrent A U x a) := by
    rw [vectorAd_covariantCurrent]
    unfold gaugeConnection
    abel
  calc
    _ = covD (gaugeConnection U A) (fun y => vectorAd U y (f y)) x a +
          comm (vectorAd U x (covariantCurrent A U x a)) (vectorAd U x (f x)) := by
      unfold covD
      nth_rw 1 [hA]
      unfold comm
      noncomm_ring
    _ = _ := by
      rw [vectorGauge_covD U A f x a hf,← vectorAd_comm,← vectorAd_add]

theorem covD_ad_difference (U : SmoothSU3 E) (A : ChartConnection E)
    (f : E → Mat3) (x a : E) (hf : DifferentiableAt ℝ f x) :
    covD A (fun y => vectorAd U y (f y)-f y) x a =
      vectorAd U x (covD A f x a)-covD A f x a +
        vectorAd U x (comm (covariantCurrent A U x a) (f x)) := by
  rw [covD_sub A (vectorAd_differentiable U hf) hf,covD_ad_same_connection U A f x a hf,vectorAd_add]
  abel

noncomputable def faceMomentumAlong (U : SmoothSU3 E) (A : ChartConnection E)
    (c : Sym2 ℝ) (a b : E) : E → Mat3 :=
  fun y => compactKineticMomentum c (covariantCurrent A U y a) (covariantCurrent A U y b)

theorem faceMomentumAlong_differentiable (U : SmoothSU3 E) (A : ChartConnection E)
    (c : Sym2 ℝ) (x a b : E) (ha : DifferentiableAt ℝ (fun y => A y a) x)
    (hb : DifferentiableAt ℝ (fun y => A y b) x) :
    DifferentiableAt ℝ (faceMomentumAlong U A c a b) x := by
  let haJ := covariantCurrent_differentiable U A x a ha
  let hbJ := covariantCurrent_differentiable U A x b hb
  exact (haJ.const_smul c.tt).add (hbJ.const_smul c.ts)

theorem comm_add_right_noether (M P Q : Mat3) :
    comm M (P+Q) = comm M P + comm M Q := by unfold comm; noncomm_ring

theorem comm_const_smul_noether (r : ℝ) (M P : Mat3) :
    comm M (r • P) = r • comm M P := by
  simp only [comm,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem kineticSymmetry_comm_cancel (c : Sym2 ℝ) (L R : Mat3) :
    comm L (compactKineticMomentum c L R) +
      comm R (compactKineticMomentum (swapFaceCoefficients c) R L) = 0 := by
  simp only [compactKineticMomentum,swapFaceCoefficients,comm_add_right_noether,comm_const_smul_noether,
    show ∀ M : Mat3, comm M M = 0 by intro M; unfold comm; exact sub_self _,
    smul_zero,zero_add,comm_swap R L,smul_neg,add_neg_cancel]

noncomputable def faceKineticCovDiv (U : SmoothSU3 E) (A : ChartConnection E)
    (c : Sym2 ℝ) (x a b : E) : Mat3 :=
  covD A (faceMomentumAlong U A c a b) x a +
    covD A (faceMomentumAlong U A (swapFaceCoefficients c) b a) x b

theorem faceKineticSource_divergence (U : SmoothSU3 E) (A : ChartConnection E)
    (c : Sym2 ℝ) (x a b : E) (ha : DifferentiableAt ℝ (fun y => A y a) x)
    (hb : DifferentiableAt ℝ (fun y => A y b) x) :
    covD A (fun y => kineticFaceCharge U A c a b y) x a +
      covD A (fun y => kineticFaceCharge U A (swapFaceCoefficients c) b a y) x b =
        vectorAd U x (faceKineticCovDiv U A c x a b) - faceKineticCovDiv U A c x a b := by
  change covD A (fun y => vectorAd U y (faceMomentumAlong U A c a b y) -
      faceMomentumAlong U A c a b y) x a +
    covD A (fun y => vectorAd U y (faceMomentumAlong U A (swapFaceCoefficients c) b a y) -
      faceMomentumAlong U A (swapFaceCoefficients c) b a y) x b = _
  rw [covD_ad_difference _ _ _ _ _ (faceMomentumAlong_differentiable U A c x a b ha hb),
    covD_ad_difference _ _ _ _ _ (faceMomentumAlong_differentiable U A (swapFaceCoefficients c) x b a hb ha)]
  unfold faceKineticCovDiv faceMomentumAlong
  rw [vectorAd_add]
  have he : vectorAd U x (comm (covariantCurrent A U x a)
      (compactKineticMomentum c (covariantCurrent A U x a) (covariantCurrent A U x b))) +
    vectorAd U x (comm (covariantCurrent A U x b)
      (compactKineticMomentum (swapFaceCoefficients c) (covariantCurrent A U x b) (covariantCurrent A U x a))) = 0 := by
    rw [← vectorAd_add,kineticSymmetry_comm_cancel]
    simp [vectorAd]
  linear_combination (norm := abel) he

theorem compensatorCurrent_differentiable (U : SmoothSU3 E) (A : ChartConnection E) (x a : E)
    (ha : DifferentiableAt ℝ (fun y => A y a) x) :
    DifferentiableAt ℝ (fun y => compensatorConnectionCurrent U A y a) x := by
  simp_rw [compensatorConnectionCurrent_covariant_sum]
  let hJ := covariantCurrent_differentiable U A x a ha
  exact hJ.add (vectorAd_differentiable U hJ)

noncomputable def faceWZFieldCore (U : SmoothSU3 E) (A : ChartConnection E) (x a b : E) : Mat3 :=
  comm (covariantCurrent A U x a) (covariantCurrent A U x b) -
    connectionCurvature A x a b - vectorAd (inverseGauge U) x (connectionCurvature A x a b)

theorem faceWZSource_divergence (U : SmoothSU3 E) (A : ChartConnection E) (x a b : E)
    (ha : DifferentiableAt ℝ (fun y => A y a) x) (hb : DifferentiableAt ℝ (fun y => A y b) x) :
    covD A (fun y => compensatorConnectionCurrent U A y b) x a -
      covD A (fun y => compensatorConnectionCurrent U A y a) x b =
        vectorAd U x (faceWZFieldCore U A x a b) - faceWZFieldCore U A x a b := by
  let L := fun y => covariantCurrent A U y a
  let R := fun y => covariantCurrent A U y b
  have hL : DifferentiableAt ℝ L x := covariantCurrent_differentiable U A x a ha
  have hR : DifferentiableAt ℝ R x := covariantCurrent_differentiable U A x b hb
  simp_rw [compensatorConnectionCurrent_covariant_sum]
  rw [covD_add _ hR (vectorAd_differentiable U hR),covD_add _ hL (vectorAd_differentiable U hL),
    covD_ad_same_connection _ _ R _ _ hR,covD_ad_same_connection _ _ L _ _ hL]
  change covD A R x a + vectorAd U x (covD A R x a + comm (L x) (R x)) -
    (covD A L x b + vectorAd U x (covD A L x b + comm (R x) (L x))) = _
  have hA : covD A R x a-covD A L x b =
      vectorAd (inverseGauge U) x (connectionCurvature A x a b) -
        connectionCurvature A x a b - comm (L x) (R x) := by
    have h := covariantMaurerCartan U A x a b ha hb
    apply eq_sub_iff_add_eq.mpr
    have hinv : vectorAd (inverseGauge U) x (connectionCurvature A x a b) =
        invField U x * connectionCurvature A x a b * U.field x := by
      unfold vectorAd
      rw [inverseGauge_invField]
      rfl
    rw [hinv]
    exact h
  have he : covD A R x a+comm (L x) (R x) - (covD A L x b + -comm (L x) (R x)) =
      (covD A R x a-covD A L x b)+(comm (L x) (R x) + comm (L x) (R x)) := by abel
  rw [show ∀ (P Q S T : Mat3), P+Q-(S+T) = (P-S)+(Q-T) by intros; abel,
    ← vectorAd_sub,comm_swap (R x) (L x),he,hA]
  unfold faceWZFieldCore
  change _ = vectorAd U x (comm (L x) (R x) - connectionCurvature A x a b -
    vectorAd (inverseGauge U) x (connectionCurvature A x a b)) -
    (comm (L x) (R x) - connectionCurvature A x a b -
      vectorAd (inverseGauge U) x (connectionCurvature A x a b))
  simp only [vectorAd_add,vectorAd_sub,vectorAd_inverse_cancel]
  abel

noncomputable def localCompactFieldCoefficient (U : SmoothSU3 E) (A : ChartConnection E)
    (c : Sym2 ℝ) (w : ℝ) (x a b : E) : Mat3 :=
  -(faceKineticCovDiv U A c x a b + (3*w) • faceWZFieldCore U A x a b)

/-- Actual time/spatial gauge sources obey the local diagonal
off-shell Ward identity. Field coefficient is written explicitly;
see its variational identification rather than assuming propagation. -/
theorem localConnectionWard_identity (U : SmoothSU3 E) (A : ChartConnection E)
    (c : Sym2 ℝ) (w : ℝ) (x a b : E)
    (ha : DifferentiableAt ℝ (fun y => A y a) x) (hb : DifferentiableAt ℝ (fun y => A y b) x) :
    covD A (fun y => localFaceCharge U A c w a b y) x a +
      covD A (fun y => localFaceCharge U A (swapFaceCoefficients c) (-w) b a y) x b +
      vectorAd U x (localCompactFieldCoefficient U A c w x a b) -
      localCompactFieldCoefficient U A c w x a b = 0 := by
  have hK (p q : E) (d : Sym2 ℝ) (hp : DifferentiableAt ℝ (fun y => A y p) x)
      (hq : DifferentiableAt ℝ (fun y => A y q) x) :
      DifferentiableAt ℝ (fun y => kineticFaceCharge U A d p q y) x := by
    let hP := faceMomentumAlong_differentiable U A d x p q hp hq
    exact (vectorAd_differentiable U hP).sub hP
  have hSa := compensatorCurrent_differentiable U A x a ha
  have hSb := compensatorCurrent_differentiable U A x b hb
  unfold localFaceCharge
  rw [covD_add A (f := fun y => kineticFaceCharge U A c a b y)
      (g := fun y => (3*w) • compensatorConnectionCurrent U A y b)
      (hK a b c ha hb) (hSb.const_smul (3*w)),
    covD_add A (f := fun y => kineticFaceCharge U A (swapFaceCoefficients c) b a y)
      (g := fun y => (3*(-w)) • compensatorConnectionCurrent U A y a)
      (hK b a (swapFaceCoefficients c) hb ha) (hSa.const_smul (3*(-w))),
    covD_const_smul _ _ hSb,covD_const_smul _ _ hSa,mul_neg,neg_smul]
  unfold localCompactFieldCoefficient
  rw [vectorAd_neg,vectorAd_add,vectorAd_smul]
  have hk := faceKineticSource_divergence U A c x a b ha hb
  have hw := faceWZSource_divergence U A x a b ha hb
  have hscaled := congrArg (fun z : Mat3 => (3*w) • z) hw
  simp only [smul_sub] at hscaled
  linear_combination (norm := abel) hk+hscaled

end SAQG.Foundation.WessZumino
