import Foundation.VariableFaceBoundaryWork
import Foundation.StripParallelPersistence

/-! Actual compact weak boundary terms cancel on a genuinely shared
strip seam by FTC, with the independent normal data stated. The
matched compact field and variation generator come from one matched
trace, not from assuming the equality of boundary work. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

abbrev VariationStrip := ℝ × StripPoint

def variedStripV : VariationStrip := (1,0)
def variedStripT : VariationStrip := (0,stripTime)
def variedStripS : VariationStrip := (0,stripSpace)

theorem variedStrip_v_hasDerivAt {f : VariationStrip → Mat3} {ε t s : ℝ}
    (hf : DifferentiableAt ℝ f (ε,(t,s))) :
    HasDerivAt (fun u => f (u,(t,s))) (dM f (ε,(t,s)) variedStripV) ε :=
  hf.hasFDerivAt.comp_hasDerivAt ε ((hasDerivAt_id ε).prodMk (hasDerivAt_const ε (t,s)))

theorem variedStrip_t_hasDerivAt {f : VariationStrip → Mat3} {ε t s : ℝ}
    (hf : DifferentiableAt ℝ f (ε,(t,s))) :
    HasDerivAt (fun u => f (ε,(u,s))) (dM f (ε,(t,s)) variedStripT) t :=
  hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t ε).prodMk
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t s)))

theorem variedStrip_s_hasDerivAt {f : VariationStrip → ℝ} {ε t s : ℝ}
    (hf : DifferentiableAt ℝ f (ε,(t,s))) :
    HasDerivAt (fun u => f (ε,(t,u))) (dR f (ε,(t,s)) variedStripS) s :=
  hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s ε).prodMk
    ((hasDerivAt_const s t).prodMk (hasDerivAt_id s)))

theorem variedStripFTC (f : VariationStrip → ℝ) (hf : ContDiff ℝ 1 f) (ε t l r : ℝ) :
    (∫ s in l..r, dR f (ε,(t,s)) variedStripS) = f (ε,(t,r)) - f (ε,(t,l)) := by
  have hDf : Continuous (fun s => dR f (ε,(t,s)) variedStripS) :=
    ((ContinuousLinearMap.apply ℝ ℝ variedStripS).continuous.comp
      (hf.continuous_fderiv (by decide))).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := l) (b := r) (f := fun s => f (ε,(t,s)))
    (f' := fun s => dR f (ε,(t,s)) variedStripS)
    (fun s _ => variedStrip_s_hasDerivAt (hf.differentiable (by decide) _))
    (hDf.intervalIntegrable l r)

noncomputable def actualCompactSpaceBoundaryTest (U : SmoothSU3 VariationStrip)
    (A : ChartConnection VariationStrip) (C : C1FaceCoefficients VariationStrip)
    (w : ℝ) (x : VariationStrip) : ℝ :=
  cutTracePair (variableCompactBoundarySpace U A C w variedStripT variedStripS x)
    (current U x variedStripV)

theorem actualCompactSpaceBoundaryTest_contDiff (U : SmoothSU3 VariationStrip)
    (A : ChartConnection VariationStrip) (C : C1FaceCoefficients VariationStrip) (w : ℝ)
    (hAt : ContDiff ℝ 1 (fun x => A x variedStripT))
    (hAs : ContDiff ℝ 1 (fun x => A x variedStripS)) :
    ContDiff ℝ 1 (actualCompactSpaceBoundaryTest U A C w) := by
  have hAd (F : VariationStrip → Mat3) (hF : ContDiff ℝ 1 F) :
      ContDiff ℝ 1 (fun y => vectorAd (inverseGauge U) y (F y)) := by
    unfold vectorAd
    rw [show invField (inverseGauge U) = U.field from funext (inverseGauge_invField U)]
    change ContDiff ℝ 1 (fun y => invField U y * F y * U.field y)
    exact (((invField_smooth U).of_le (by decide)).mul hF).mul (U.smooth.of_le (by decide))
  have hCurr (e : VariationStrip) (hA : ContDiff ℝ 1 (fun x => A x e)) :
      ContDiff ℝ 1 (fun x => covariantCurrent A U x e) := by
    have he (y : VariationStrip) : invField U y * A y e * U.field y =
        vectorAd (inverseGauge U) y (A y e) := by
      unfold vectorAd
      rw [inverseGauge_invField]
      rfl
    simp_rw [covariantCurrent_split,he]
    exact ((current_contDiff_one U e).add (hAd _ hA)).sub hA
  let P := variableFaceMomentum U A C.swap variedStripS variedStripT
  have hP : ContDiff ℝ 1 P :=
    (C.ss_smooth.smul (hCurr _ hAs)).add (C.ts_smooth.smul (hCurr _ hAt))
  have hN : ContDiff ℝ 1 (faceCompensatorN U A variedStripT) := hAt.add (hAd _ hAt)
  have hB : ContDiff ℝ 1 (variableCompactBoundarySpace U A C w variedStripT variedStripS) :=
    hP.add (hN.const_smul (3*w))
  exact (Complex.reCLM.contDiff.comp (traceCLM.contDiff.comp
    (hB.mul (current_contDiff_one U variedStripV)))).neg

theorem actualCompactSpaceBoundaryTest_matches (U V : SmoothSU3 VariationStrip)
    (A B : ChartConnection VariationStrip) (C D : C1FaceCoefficients VariationStrip)
    (wL wR l r ε t : ℝ)
    (hTrace : ∀ u τ, U.field (u,(τ,r)) = V.field (u,(τ,l)))
    (hA : A (ε,(t,r)) variedStripT = B (ε,(t,l)) variedStripT)
    (hC : C.form (ε,(t,r)) = D.form (ε,(t,l))) (hW : wL = wR)
    (hNormal : covariantCurrent A U (ε,(t,r)) variedStripS =
      covariantCurrent B V (ε,(t,l)) variedStripS) :
    actualCompactSpaceBoundaryTest U A C wL (ε,(t,r)) =
      actualCompactSpaceBoundaryTest V B D wR (ε,(t,l)) := by
  let x : VariationStrip := (ε,(t,r))
  let y : VariationStrip := (ε,(t,l))
  have hU : U.field x = V.field y := hTrace ε t
  have hI : invField U x = invField V y := congrArg star hU
  have hT' : dM U.field x variedStripT = dM V.field y variedStripT := by
    have h₁ := variedStrip_t_hasDerivAt ((U.smooth.differentiable (by decide)) x)
    have h₂ := variedStrip_t_hasDerivAt ((V.smooth.differentiable (by decide)) y)
    rw [funext (hTrace ε)] at h₁
    exact h₁.unique h₂
  have hV' : dM U.field x variedStripV = dM V.field y variedStripV := by
    have h₁ := variedStrip_v_hasDerivAt ((U.smooth.differentiable (by decide)) x)
    have h₂ := variedStrip_v_hasDerivAt ((V.smooth.differentiable (by decide)) y)
    rw [funext (fun u => hTrace u t)] at h₁
    exact h₁.unique h₂
  have hEta : current U x variedStripV = current V y variedStripV := by
    unfold current
    rw [hI,hV']
  have hT : covariantCurrent A U x variedStripT = covariantCurrent B V y variedStripT := by
    rw [covariantCurrent_split,covariantCurrent_split]
    unfold current
    rw [hI,hT',hU,show A x variedStripT = B y variedStripT from hA]
  have hN : faceCompensatorN U A variedStripT x = faceCompensatorN V B variedStripT y := by
    unfold faceCompensatorN vectorAd
    rw [inverseGauge_invField,inverseGauge_invField]
    change A x variedStripT + invField U x * A x variedStripT * U.field x = _
    rw [hI,hU,show A x variedStripT = B y variedStripT from hA]
    rfl
  change actualCompactSpaceBoundaryTest U A C wL x = actualCompactSpaceBoundaryTest V B D wR y
  unfold actualCompactSpaceBoundaryTest variableCompactBoundarySpace variableFaceMomentum
  simp only [C1FaceCoefficients.swap,swapFaceCoefficients,compactKineticMomentum]
  rw [show C.form x = D.form y from hC,hW,show covariantCurrent A U x variedStripS =
    covariantCurrent B V y variedStripS from hNormal,hT,hEta,hN]

/-- Integrated signed compact seam cancellation, proved with actual
boundary coefficients from the variable-coefficient weak action and
real derivatives in the strip coordinate. Outer-end work remains. -/
theorem actualCompactSpaceBoundary_twoStrips (U V : SmoothSU3 VariationStrip)
    (A B : ChartConnection VariationStrip) (C D : C1FaceCoefficients VariationStrip)
    (wL wR l₁ r₁ l₂ r₂ ε t : ℝ)
    (hTrace : ∀ u τ, U.field (u,(τ,r₁)) = V.field (u,(τ,l₂)))
    (hA : A (ε,(t,r₁)) variedStripT = B (ε,(t,l₂)) variedStripT)
    (hC : C.form (ε,(t,r₁)) = D.form (ε,(t,l₂))) (hW : wL = wR)
    (hNormal : covariantCurrent A U (ε,(t,r₁)) variedStripS =
      covariantCurrent B V (ε,(t,l₂)) variedStripS)
    (hAt : ContDiff ℝ 1 (fun x => A x variedStripT)) (hAs : ContDiff ℝ 1 (fun x => A x variedStripS))
    (hBt : ContDiff ℝ 1 (fun x => B x variedStripT)) (hBs : ContDiff ℝ 1 (fun x => B x variedStripS)) :
    (∫ s in l₁..r₁, dR (actualCompactSpaceBoundaryTest U A C wL) (ε,(t,s)) variedStripS) +
      (∫ s in l₂..r₂, dR (actualCompactSpaceBoundaryTest V B D wR) (ε,(t,s)) variedStripS) =
      actualCompactSpaceBoundaryTest V B D wR (ε,(t,r₂)) -
        actualCompactSpaceBoundaryTest U A C wL (ε,(t,l₁)) := by
  rw [variedStripFTC _ (actualCompactSpaceBoundaryTest_contDiff U A C wL hAt hAs),
    variedStripFTC _ (actualCompactSpaceBoundaryTest_contDiff V B D wR hBt hBs),
    actualCompactSpaceBoundaryTest_matches U V A B C D wL wR l₂ r₁ ε t hTrace hA hC hW hNormal]
  ring

end SAQG.Foundation.WessZumino
