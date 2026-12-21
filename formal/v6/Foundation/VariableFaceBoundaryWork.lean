import Foundation.VariableFaceVariation

/-! The actual differentiable weak compact boundary work, retaining
the topological WZ compensator corner with its orientation. This
rewrites the earlier variational divergences, rather than supposing
that a compact seam term is absent. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dR_real_sub {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (a : E) :
    dR (fun y => f y-g y) x a = dR f x a-dR g x a := by
  change fderiv ℝ (f-g) x a = _
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  rfl

theorem faceCompensatorN_differentiable (U : SmoothSU3 E) (A : ChartConnection E) (x a : E)
    (ha : DifferentiableAt ℝ (fun y => A y a) x) :
    DifferentiableAt ℝ (faceCompensatorN U A a) x :=
  ha.add (vectorAd_differentiable (inverseGauge U) ha)

theorem faceCompensator_corner_pair_derivative (U : SmoothSU3 E) (A : ChartConnection E)
    (x v e d : E) (ha : DifferentiableAt ℝ (fun y => A y e) x) :
    dR (fun y => cutTracePair (faceCompensatorN U A e y) (current U y v)) x d =
      -(dC (faceWZCornerOneForm U A v e) x d).re := by
  let F := faceWZCornerOneForm U A v e
  have hη := (current_contDiff_one U v).differentiable (by decide) x
  have hF : DifferentiableAt ℝ F x :=
    traceCLM.differentiableAt.comp x ((faceCompensatorN_differentiable U A x e ha).mul hη)
  let L : ℂ →L[ℝ] ℝ := -Complex.reCLM
  change fderiv ℝ (L ∘ F) x d = _
  rw [(L.hasFDerivAt.comp x hF.hasFDerivAt).fderiv]
  rfl

noncomputable def variableCompactBoundaryTime (U : SmoothSU3 E) (A : ChartConnection E)
    (C : C1FaceCoefficients E) (w : ℝ) (a b x : E) : Mat3 :=
  variableFaceMomentum U A C a b x - (3*w) • faceCompensatorN U A b x

noncomputable def variableCompactBoundarySpace (U : SmoothSU3 E) (A : ChartConnection E)
    (C : C1FaceCoefficients E) (w : ℝ) (a b x : E) : Mat3 :=
  variableFaceMomentum U A C.swap b a x + (3*w) • faceCompensatorN U A a x

/-- With the standard (a,b) face orientation, the outward space
variation is the upper value minus the lower value of this boundary
pairing. Sewing must use the actual kinetic momentum plus the signed
topological A-dependent corner. -/
theorem variableCompact_tangentBoundary_exact (U : SmoothSU3 E) (A : ChartConnection E)
    (C : C1FaceCoefficients E) (w : ℝ) (x v a b : E)
    (ha : DifferentiableAt ℝ (fun y => A y a) x) (hb : DifferentiableAt ℝ (fun y => A y b) x) :
    variableKineticFieldTangentDivergence U A C x v a b +
      (3*w)*(faceWZCornerExterior U A v a b x).re =
    dR (fun y => cutTracePair (variableCompactBoundaryTime U A C w a b y)
      (current U y v)) x a +
    dR (fun y => cutTracePair (variableCompactBoundarySpace U A C w a b y)
      (current U y v)) x b := by
  let P := fun y => cutTracePair (variableFaceMomentum U A C a b y) (current U y v)
  let Q := fun y => cutTracePair (variableFaceMomentum U A C.swap b a y) (current U y v)
  let J := fun y => cutTracePair (faceCompensatorN U A a y) (current U y v)
  let K := fun y => cutTracePair (faceCompensatorN U A b y) (current U y v)
  have hη := (current_contDiff_one U v).differentiable (by decide) x
  have hP : DifferentiableAt ℝ P x := cutTracePair_diff
    (variableFaceMomentum_differentiable U A C x a b ha hb) hη
  have hQ : DifferentiableAt ℝ Q x := cutTracePair_diff
    (variableFaceMomentum_differentiable U A C.swap x b a hb ha) hη
  have hJ : DifferentiableAt ℝ J x := cutTracePair_diff (faceCompensatorN_differentiable U A x a ha) hη
  have hK : DifferentiableAt ℝ K x := cutTracePair_diff (faceCompensatorN_differentiable U A x b hb) hη
  have e₁ : (fun y => cutTracePair (variableCompactBoundaryTime U A C w a b y) (current U y v)) =
      (fun y => P y-(3*w)*K y) := by
    funext y
    simp [variableCompactBoundaryTime,P,K,cutTracePair_sub_left,cutTracePair_smul_left]
  have e₂ : (fun y => cutTracePair (variableCompactBoundarySpace U A C w a b y) (current U y v)) =
      (fun y => Q y+(3*w)*J y) := by
    funext y
    simp [variableCompactBoundarySpace,Q,J,cutTracePair_add_left,cutTracePair_smul_left]
  rw [e₁,e₂,dR_real_sub hP (hK.const_mul (3*w)),dR_add hQ (hJ.const_mul (3*w)),
    dR_const_mul _ hK,dR_const_mul _ hJ]
  change dR P x a+dR Q x b+(3*w)*(dC (faceWZCornerOneForm U A v b) x a -
    dC (faceWZCornerOneForm U A v a) x b).re =
    dR P x a-(3*w)*dR K x a+(dR Q x b+(3*w)*dR J x b)
  rw [show dR K x a = _ from faceCompensator_corner_pair_derivative U A x v b a hb,
    show dR J x b = _ from faceCompensator_corner_pair_derivative U A x v a b ha,Complex.sub_re]
  ring

end SAQG.Foundation.WessZumino
