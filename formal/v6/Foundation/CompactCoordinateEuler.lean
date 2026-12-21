import Foundation.CompactCoordinateTorsion

/-! Long manuscript 439–451: actual coordinate compact kinetic plus
local WZ-potential density. The arbitrary auxiliary Lorentz inverse
is supplied by the genuine densitized inverse construction. Metric
compatibility converts the true kinetic variation to covariant
momentum divergence; the actual three-form contributes only the
first-jet term, with both surface divergences exhibited. -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coordCLM_smul_apply {A D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup D] [NormedSpace ℝ D] (c : ℝ) (L : A →L[ℝ] D) (x : A) :
    (c • L) x = c • L x := rfl

noncomputable def coordMetricVariationPair (M : NullTargetMetric E)
    (X η : NullEmbedChart → E) (p a b : NullEmbedChart) : ℝ :=
  M.metric (X p) (nullEmbedCov M X η p a) (nullEmbedJet X p b) +
    M.metric (X p) (nullEmbedJet X p a) (nullEmbedCov M X η p b)

theorem coordMetricPair_actual_variation (M : NullTargetMetric E)
    (X η : NullEmbedChart → E) (p a b : NullEmbedChart)
    (hX : DifferentiableAt ℝ X p) (hη : DifferentiableAt ℝ η p) :
    HasDerivAt (fun t : ℝ => M.metric (nullEmbedVariation X η t p)
      (nullEmbedJet (nullEmbedVariation X η t) p a)
      (nullEmbedJet (nullEmbedVariation X η t) p b))
      (coordMetricVariationPair M X η p a b) 0 := by
  let Y (t : ℝ) : E := X p+t • η p
  have hY : HasDerivAt Y (η p) 0 := nullEmbedVariation_line (X p) (η p)
  have hm := (M.smooth.differentiable (by decide) (X p)).hasFDerivAt
  have h0 : X p = Y 0 := by simp [Y]
  have hc₀ := HasFDerivAt.comp_hasDerivAt_of_eq (f := Y) (l := M.metric) (0:ℝ) hm hY h0
  have hc : HasDerivAt (fun t : ℝ => M.metric (X p+t • η p))
      (fderiv ℝ M.metric (X p) (η p)) 0 := by
    simpa only [Y,Function.comp_def] using hc₀
  have hLeft := nullEmbedVariation_line (nullEmbedJet X p a) (nullEmbedJet η p a)
  have hRight := nullEmbedVariation_line (nullEmbedJet X p b) (nullEmbedJet η p b)
  have hp := (hc.clm_apply hLeft).clm_apply hRight
  have hP : HasDerivAt (fun t : ℝ => M.metric (X p+t • η p)
      (nullEmbedJet X p a+t • nullEmbedJet η p a)
      (nullEmbedJet X p b+t • nullEmbedJet η p b))
      (fderiv ℝ M.metric (X p) (η p) (nullEmbedJet X p a) (nullEmbedJet X p b) +
        M.metric (X p) (nullEmbedJet η p a) (nullEmbedJet X p b) +
          M.metric (X p) (nullEmbedJet X p a) (nullEmbedJet η p b)) 0 := by
    simpa only [zero_smul,add_zero,nullCLM_add_apply] using hp
  have he : (fun t : ℝ => M.metric (nullEmbedVariation X η t p)
      (nullEmbedJet (nullEmbedVariation X η t) p a)
      (nullEmbedJet (nullEmbedVariation X η t) p b)) =
      (fun t : ℝ => M.metric (X p+t • η p)
      (nullEmbedJet X p a+t • nullEmbedJet η p a)
      (nullEmbedJet X p b+t • nullEmbedJet η p b)) := by
    funext t
    rw [nullEmbedVariedJet X η p a t hX hη,nullEmbedVariedJet X η p b t hX hη]
    rfl
  have hEq : coordMetricVariationPair M X η p a b =
      fderiv ℝ M.metric (X p) (η p) (nullEmbedJet X p a) (nullEmbedJet X p b) +
        M.metric (X p) (nullEmbedJet η p a) (nullEmbedJet X p b) +
          M.metric (X p) (nullEmbedJet X p a) (nullEmbedJet η p b) := by
    rw [M.compatible,M.torsionFree (X p) (η p) (nullEmbedJet X p a),
      M.torsionFree (X p) (η p) (nullEmbedJet X p b)]
    simp only [coordMetricVariationPair,nullEmbedCov,map_add,nullCLM_add_apply]
    ring
  rw [he,hEq]
  exact hP

noncomputable def coordCompactKinetic (M : NullTargetMetric E)
    (C : C1FaceCoefficients NullEmbedChart) (X : NullEmbedChart → E) (p : NullEmbedChart) : ℝ :=
  let U := nullEmbedJet X p nullU
  let V := nullEmbedJet X p nullV
  (C.form p).tt/2*M.metric (X p) U U + (C.form p).ts*M.metric (X p) U V +
    (C.form p).ss/2*M.metric (X p) V V

noncomputable def coordKineticRawVariation (M : NullTargetMetric E)
    (C : C1FaceCoefficients NullEmbedChart) (X η : NullEmbedChart → E) (p : NullEmbedChart) : ℝ :=
  (C.form p).tt/2*coordMetricVariationPair M X η p nullU nullU +
    (C.form p).ts*coordMetricVariationPair M X η p nullU nullV +
    (C.form p).ss/2*coordMetricVariationPair M X η p nullV nullV

theorem coordCompactKinetic_actual_variation (M : NullTargetMetric E)
    (C : C1FaceCoefficients NullEmbedChart) (X η : NullEmbedChart → E) (p : NullEmbedChart)
    (hX : DifferentiableAt ℝ X p) (hη : DifferentiableAt ℝ η p) :
    HasDerivAt (fun t => coordCompactKinetic M C (nullEmbedVariation X η t) p)
      (coordKineticRawVariation M C X η p) 0 :=
  HasDerivAt.fun_add (HasDerivAt.fun_add
      (HasDerivAt.const_mul ((C.form p).tt/2) (coordMetricPair_actual_variation M X η p nullU nullU hX hη))
      (HasDerivAt.const_mul (C.form p).ts (coordMetricPair_actual_variation M X η p nullU nullV hX hη)))
    (HasDerivAt.const_mul ((C.form p).ss/2) (coordMetricPair_actual_variation M X η p nullV nullV hX hη))

noncomputable def coordCompactMomU (C : C1FaceCoefficients NullEmbedChart)
    (X : NullEmbedChart → E) (p : NullEmbedChart) : E :=
  (C.form p).tt • nullEmbedJet X p nullU+(C.form p).ts • nullEmbedJet X p nullV

noncomputable def coordCompactMomV (C : C1FaceCoefficients NullEmbedChart)
    (X : NullEmbedChart → E) (p : NullEmbedChart) : E :=
  (C.form p).ts • nullEmbedJet X p nullU+(C.form p).ss • nullEmbedJet X p nullV

theorem coordCompactMomU_diff (C : C1FaceCoefficients NullEmbedChart) (X : NullEmbedChart → E)
    (hX : ContDiff ℝ 2 X) (p : NullEmbedChart) : DifferentiableAt ℝ (coordCompactMomU C X) p := by
  let hU := (nullEmbedJet_contDiff X hX nullU).differentiable (by decide) p
  let hV := (nullEmbedJet_contDiff X hX nullV).differentiable (by decide) p
  exact (((C.tt_smooth.differentiable (by decide) p).smul hU).add
    ((C.ts_smooth.differentiable (by decide) p).smul hV))

theorem coordCompactMomV_diff (C : C1FaceCoefficients NullEmbedChart) (X : NullEmbedChart → E)
    (hX : ContDiff ℝ 2 X) (p : NullEmbedChart) : DifferentiableAt ℝ (coordCompactMomV C X) p := by
  let hU := (nullEmbedJet_contDiff X hX nullU).differentiable (by decide) p
  let hV := (nullEmbedJet_contDiff X hX nullV).differentiable (by decide) p
  exact (((C.ts_smooth.differentiable (by decide) p).smul hU).add
    ((C.ss_smooth.differentiable (by decide) p).smul hV))

noncomputable def coordCompactCovDiv (M : NullTargetMetric E)
    (C : C1FaceCoefficients NullEmbedChart) (X : NullEmbedChart → E) (p : NullEmbedChart) : E :=
  nullEmbedCov M X (coordCompactMomU C X) p nullU+
    nullEmbedCov M X (coordCompactMomV C X) p nullV

noncomputable def coordKineticTangentBoundary (M : NullTargetMetric E)
    (C : C1FaceCoefficients NullEmbedChart) (X η : NullEmbedChart → E) (p : NullEmbedChart) : ℝ :=
  dR (fun q => M.metric (X q) (η q) (coordCompactMomU C X q)) p nullU +
    dR (fun q => M.metric (X q) (η q) (coordCompactMomV C X q)) p nullV

theorem coordKineticRawVariation_by_parts (M : NullTargetMetric E)
    (C : C1FaceCoefficients NullEmbedChart) (X η : NullEmbedChart → E) (p : NullEmbedChart)
    (hX : ContDiff ℝ 2 X) (hη : DifferentiableAt ℝ η p) :
    coordKineticRawVariation M C X η p = coordKineticTangentBoundary M C X η p -
      M.metric (X p) (η p) (coordCompactCovDiv M C X p) := by
  have hXd := hX.differentiable (by decide) p
  unfold coordKineticTangentBoundary coordCompactCovDiv coordKineticRawVariation coordMetricVariationPair
  rw [nullMetricPair_derivative M X η _ p nullU hXd hη (coordCompactMomU_diff C X hX p),
      nullMetricPair_derivative M X η _ p nullV hXd hη (coordCompactMomV_diff C X hX p),
      M.symmetric (X p) (nullEmbedJet X p nullU) (nullEmbedCov M X η p nullU),
      M.symmetric (X p) (nullEmbedJet X p nullU) (nullEmbedCov M X η p nullV),
      M.symmetric (X p) (nullEmbedJet X p nullV) (nullEmbedCov M X η p nullV)]
  simp only [coordCompactMomU,coordCompactMomV,map_add,map_smul,smul_eq_mul]
  ring

noncomputable def coordCompactLocalAction (M : NullTargetMetric E) (B : WZTwoFormOn E)
    (C : C1FaceCoefficients NullEmbedChart) (X : NullEmbedChart → E) (p : NullEmbedChart) : ℝ :=
  coordCompactKinetic M C X p+coordBActionDensity B X p

noncomputable def coordCompactTorsionForce (B : WZTwoFormOn E)
    (X : NullEmbedChart → E) (p : NullEmbedChart) (v : E) : ℝ :=
  extDeriv B (X p) ![v,nullEmbedJet X p nullU,nullEmbedJet X p nullV]

noncomputable def coordCompactEL (M : NullTargetMetric E) (B : WZTwoFormOn E)
    (C : C1FaceCoefficients NullEmbedChart) (X : NullEmbedChart → E)
    (p : NullEmbedChart) (v : E) : ℝ :=
  -M.metric (X p) v (coordCompactCovDiv M C X p)+coordCompactTorsionForce B X p v

theorem coordCompactTorsion_depends_only_first_jets (B : WZTwoFormOn E)
    (X Y : NullEmbedChart → E) (p : NullEmbedChart) (v : E)
    (h0 : X p = Y p) (hU : nullEmbedJet X p nullU = nullEmbedJet Y p nullU)
    (hV : nullEmbedJet X p nullV = nullEmbedJet Y p nullV) :
    coordCompactTorsionForce B X p v = coordCompactTorsionForce B Y p v := by
  unfold coordCompactTorsionForce
  rw [h0,hU,hV]

theorem coordCompactLocalAction_variation (M : NullTargetMetric E) (B : WZTwoFormOn E)
    (hB : ContDiff ℝ 1 B) (C : C1FaceCoefficients NullEmbedChart) (X η : NullEmbedChart → E)
    (hX : ContDiff ℝ 2 X) (p : NullEmbedChart) (hη : DifferentiableAt ℝ η p) :
    HasDerivAt (fun t => coordCompactLocalAction M B C (nullEmbedVariation X η t) p)
      (coordCompactEL M B C X p (η p)+
        coordKineticTangentBoundary M C X η p+coordBTangentBoundary B X η p) 0 := by
  have hK := coordCompactKinetic_actual_variation M C X η p (hX.differentiable (by decide) p) hη
  have hW := coordBAction_actual_variation B hB X η hX p hη
  have hFull := HasDerivAt.fun_add hK hW
  rw [coordKineticRawVariation_by_parts M C X η p hX hη] at hFull
  have he : coordCompactEL M B C X p (η p)+
      coordKineticTangentBoundary M C X η p+coordBTangentBoundary B X η p =
      (coordKineticTangentBoundary M C X η p-M.metric (X p) (η p) (coordCompactCovDiv M C X p))+
       (extDeriv B (X p) ![η p,nullEmbedJet X p nullU,nullEmbedJet X p nullV]+coordBTangentBoundary B X η p) := by
    unfold coordCompactEL coordCompactTorsionForce
    ring
  rw [he]
  exact hFull

theorem coordCompactLocalAction_stationary_iff (M : NullTargetMetric E) (B : WZTwoFormOn E)
    (hB : ContDiff ℝ 1 B) (C : C1FaceCoefficients NullEmbedChart) (X : NullEmbedChart → E)
    (hX : ContDiff ℝ 2 X) (p : NullEmbedChart) :
    (∀ η : NullEmbedChart → E, DifferentiableAt ℝ η p →
      HasDerivAt (fun t => coordCompactLocalAction M B C (nullEmbedVariation X η t) p)
        (coordKineticTangentBoundary M C X η p+coordBTangentBoundary B X η p) 0) ↔
      ∀ v : E, coordCompactEL M B C X p v = 0 := by
  constructor
  · intro hs v
    let η : NullEmbedChart → E := fun _ => v
    have hη : DifferentiableAt ℝ η p := differentiableAt_const v
    have he := (coordCompactLocalAction_variation M B hB C X η hX p hη).unique (hs η hη)
    change coordCompactEL M B C X p v+_+_ = _ at he
    linarith
  · intro hs η hη
    have h := coordCompactLocalAction_variation M B hB C X η hX p hη
    simpa only [hs,zero_add] using h

/-- In the source formula the coefficients inside the Levi–Civita
divergence are those of the actual regular auxiliary densitized inverse,
with the physical factor (Tκ) and minus sign as in the kinetic density. -/
theorem coordCompactActualAuxiliary_stationary_iff
    (M : NullTargetMetric E) (B : WZTwoFormOn E) (hB : ContDiff ℝ 1 B)
    (T κ : ℝ) (γ : C1FaceCoefficients NullEmbedChart) (hγ : ∀ p, (γ.form p).det < 0)
    (X : NullEmbedChart → E) (hX : ContDiff ℝ 2 X) (p : NullEmbedChart) :
    let C := auxiliaryCompactCoefficients T κ γ hγ
    (∀ η : NullEmbedChart → E, DifferentiableAt ℝ η p →
      HasDerivAt (fun t => coordCompactLocalAction M B C (nullEmbedVariation X η t) p)
        (coordKineticTangentBoundary M C X η p+coordBTangentBoundary B X η p) 0) ↔
      ∀ v : E, -M.metric (X p) v (coordCompactCovDiv M C X p)+
        extDeriv B (X p) ![v,nullEmbedJet X p nullU,nullEmbedJet X p nullV] = 0 :=
  coordCompactLocalAction_stationary_iff M B hB (auxiliaryCompactCoefficients T κ γ hγ) X hX p

#print axioms coordCompactActualAuxiliary_stationary_iff
#print axioms coordCompactTorsion_depends_only_first_jets

end SAQG.Foundation.WessZumino
