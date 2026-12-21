import Foundation.VariableAuxiliaryStrip

/-! An actual opposed seam between smooth rectangular owners. The
matched time restriction determines the tangential current by a
real derivative; it does not force the normal current. The uncancelled
signed source is computed explicitly, including kinetic-coefficient
and WZ-level jumps, before proving the matched case. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

theorem stripSeam_vectorAd_field_eq (U V : SmoothSU3 StripPoint) (x y : StripPoint)
    (hU : U.field x = V.field y) (R : Mat3) :
    vectorAd U x R = vectorAd V y R := by
  unfold vectorAd invField
  rw [hU]

theorem stripSeam_tangentialDerivative_eq (U V : SmoothSU3 StripPoint)
    (r l t : ℝ) (hTrace : ∀ τ, U.field (τ,r) = V.field (τ,l)) :
    dM U.field (t,r) stripTime = dM V.field (t,l) stripTime := by
  have h₁ := stripDt_hasDerivAt U.field (U.smooth.of_le (by decide)) t r
  have h₂ := stripDt_hasDerivAt V.field (V.smooth.of_le (by decide)) t l
  rw [funext hTrace] at h₁
  exact h₁.unique h₂

theorem stripSeam_tangentialCurrent_eq (U V : SmoothSU3 StripPoint)
    (A B : ChartConnection StripPoint) (r l t : ℝ)
    (hTrace : ∀ τ, U.field (τ,r) = V.field (τ,l))
    (hA : A (t,r) stripTime = B (t,l) stripTime) :
    covariantCurrent A U (t,r) stripTime = covariantCurrent B V (t,l) stripTime := by
  rw [covariantCurrent_split,covariantCurrent_split]
  unfold current invField
  rw [hTrace t,stripSeam_tangentialDerivative_eq U V r l t hTrace,hA]

noncomputable def variableStripSpatialMomentum (U : SmoothSU3 StripPoint)
    (A : ChartConnection StripPoint) (C : C1FaceCoefficients StripPoint) (x : StripPoint) : Mat3 :=
  (C.form x).ss • covariantCurrent A U x stripSpace +
    (C.form x).ts • covariantCurrent A U x stripTime

theorem variableActualStripFlux_split (U : SmoothSU3 StripPoint) (A : ChartConnection StripPoint)
    (C : C1FaceCoefficients StripPoint) (w : ℝ) (x : StripPoint) :
    actualVariableStripFlux U A C w x =
      vectorAd U x (variableStripSpatialMomentum U A C x) -
        variableStripSpatialMomentum U A C x -
        (3*w) • (covariantCurrent A U x stripTime + vectorAd U x (covariantCurrent A U x stripTime)) := by
  unfold actualVariableStripFlux variableLocalFaceCharge variableKineticFaceCharge
    kineticFaceCharge compactKineticConnectionSource variableStripSpatialMomentum
  rw [compensatorConnectionCurrent_covariant_sum]
  simp only [C1FaceCoefficients.swap,swapFaceCoefficients,compactKineticMomentum,mul_neg,neg_smul,
    sub_eq_add_neg]

noncomputable def stripSeamKineticJump (U V : SmoothSU3 StripPoint) (A B : ChartConnection StripPoint)
    (C D : C1FaceCoefficients StripPoint) (r l t : ℝ) : Mat3 :=
  (C.form (t,r)).ss • covariantCurrent A U (t,r) stripSpace -
    (D.form (t,l)).ss • covariantCurrent B V (t,l) stripSpace +
    ((C.form (t,r)).ts-(D.form (t,l)).ts) • covariantCurrent A U (t,r) stripTime

theorem variableStripSeam_flux_jump (U V G H : SmoothSU3 StripPoint)
    (A B : ChartConnection StripPoint) (C D : C1FaceCoefficients StripPoint)
    (wL wR r l t : ℝ)
    (hTrace : ∀ τ, U.field (τ,r) = V.field (τ,l))
    (hA : A (t,r) stripTime = B (t,l) stripTime)
    (hFrame : G.field (t,r) = H.field (t,l)) :
    stripInFrame G (actualVariableStripFlux U A C wL) (t,r) -
      stripInFrame H (actualVariableStripFlux V B D wR) (t,l) =
    vectorAd G (t,r)
      (vectorAd U (t,r) (stripSeamKineticJump U V A B C D r l t) -
        stripSeamKineticJump U V A B C D r l t -
        (3*(wL-wR)) • (covariantCurrent A U (t,r) stripTime +
          vectorAd U (t,r) (covariantCurrent A U (t,r) stripTime))) := by
  have ht := stripSeam_tangentialCurrent_eq U V A B r l t hTrace hA
  have hAd (M : Mat3) : vectorAd V (t,l) M = vectorAd U (t,r) M :=
    (stripSeam_vectorAd_field_eq U V (t,r) (t,l) (hTrace t) M).symm
  have hG (M : Mat3) : vectorAd H (t,l) M = vectorAd G (t,r) M :=
    (stripSeam_vectorAd_field_eq G H (t,r) (t,l) hFrame M).symm
  have hP : variableStripSpatialMomentum U A C (t,r) -
      variableStripSpatialMomentum V B D (t,l) = stripSeamKineticJump U V A B C D r l t := by
    unfold variableStripSpatialMomentum stripSeamKineticJump
    rw [← ht,sub_smul]
    abel
  unfold stripInFrame
  rw [hG,← vectorAd_sub]
  apply congrArg (fun M : Mat3 => vectorAd G (t,r) M)
  rw [variableActualStripFlux_split,variableActualStripFlux_split,← ht]
  simp_rw [hAd,← hP,vectorAd_sub,mul_sub,sub_smul]
  abel

theorem variableStripSeam_matched_flux_cancel (U V G H : SmoothSU3 StripPoint)
    (A B : ChartConnection StripPoint) (C D : C1FaceCoefficients StripPoint)
    (wL wR r l t : ℝ)
    (hTrace : ∀ τ, U.field (τ,r) = V.field (τ,l))
    (hA : A (t,r) stripTime = B (t,l) stripTime)
    (hFrame : G.field (t,r) = H.field (t,l))
    (hC : C.form (t,r) = D.form (t,l)) (hW : wL = wR)
    (hNormal : covariantCurrent A U (t,r) stripSpace = covariantCurrent B V (t,l) stripSpace) :
    stripInFrame G (actualVariableStripFlux U A C wL) (t,r) -
      stripInFrame H (actualVariableStripFlux V B D wR) (t,l) = 0 := by
  rw [variableStripSeam_flux_jump U V G H A B C D wL wR r l t hTrace hA hFrame]
  simp [stripSeamKineticJump,hC,hW,hNormal,vectorAd]

end SAQG.Foundation.WessZumino
