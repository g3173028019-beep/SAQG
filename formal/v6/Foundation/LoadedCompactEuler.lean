import Foundation.LoadedCompactAreaVariation
import Foundation.ChiralCompactFlux

/-! Pointwise equality between the true loaded determinant compact
variation and its auxiliary Polyakov Euler description, with the
actual gauged WZ corner and normal work. The coefficient is frozen
only for the one compact differential, not for tangent integration
by parts. Positive conformal scaling does not change it. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem covariantCurrent_contDiff_regular (U : SmoothSU3 E) (A : ChartConnection E)
    (a : E) (hA : ContDiff ℝ 1 (fun y => A y a)) :
    ContDiff ℝ 1 (fun y => covariantCurrent A U y a) := by
  simp_rw [covariantCurrent_split]
  have hI := (invField_smooth U).of_le (show (1:WithTop ℕ∞) ≤ 2 by decide)
  exact ((current_contDiff_one U a).add ((hI.mul hA).mul (U.smooth.of_le (by decide)))).sub hA

theorem cutTracePair_contDiff_regular {f g : E → Mat3} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun y => cutTracePair (f y) (g y)) :=
  (Complex.reCLM.contDiff.comp (traceCLM.contDiff.comp (hf.mul hg))).neg

noncomputable def loadedCompactGammaField (κ : ℝ) (q : C1FaceCoefficients E)
    (U : SmoothSU3 E) (A : ChartConnection E) (a b : E)
    (ha : ContDiff ℝ 1 (fun y => A y a)) (hb : ContDiff ℝ 1 (fun y => A y b)) :
    C1FaceCoefficients E := by
  let hL := covariantCurrent_contDiff_regular U A a ha
  let hR := covariantCurrent_contDiff_regular U A b hb
  exact ⟨fun y => loadedCompactGamma κ (q.form y) (covariantCurrent A U y a) (covariantCurrent A U y b),
    q.tt_smooth.add (contDiff_const.mul (cutTracePair_contDiff_regular hL hL)),
    q.ts_smooth.add (contDiff_const.mul (cutTracePair_contDiff_regular hL hR)),
    q.ss_smooth.add (contDiff_const.mul (cutTracePair_contDiff_regular hR hR))⟩

/-- The same loaded area action supplies the compact Euler term and
actual boundary work. The induced-metric variation and the
independent homogeneous WZ normalization are explicit. -/
theorem actualLoadedCompactEuler_variation (T κ w : ℝ) (q : C1FaceCoefficients E)
    (U : SmoothSU3 E) (A : ChartConnection E) (x v a b : E)
    (ha : ContDiff ℝ 1 (fun y => A y a)) (hb : ContDiff ℝ 1 (fun y => A y b))
    (hD : ∀ y, ((loadedCompactGammaField κ q U A a b ha hb).form y).det < 0)
    (hfixa : dM (fun y => A y a) x v = 0) (hfixb : dM (fun y => A y b) x v = 0) :
    let Γ := loadedCompactGammaField κ q U A a b ha hb
    let C := auxiliaryCompactCoefficients T κ Γ hD
    dR (fun y => loadedCompactAreaDensity T κ (q.form y) (covariantCurrent A U y a)
      (covariantCurrent A U y b)) x v +
        w*(3*cartanDensity U v a b x-3*dC (gaugeBoundaryCompensator U A a b) x v).re =
      (T/(2*Real.sqrt (-(Γ.form x).det)))*gammaVariationCofactor (Γ.form x) (q.direction x v) +
        cutTracePair (variableCompactFieldCoefficient U A C w x a b) (current U x v) +
        dR (fun y => cutTracePair (variableCompactBoundaryTime U A C w a b y)
          (current U y v)) x a +
        dR (fun y => cutTracePair (variableCompactBoundarySpace U A C w a b y)
          (current U y v)) x b := by
  let Γ := loadedCompactGammaField κ q U A a b ha hb
  let C := auxiliaryCompactCoefficients T κ Γ hD
  let f := fun y => covariantCurrent A U y a
  let g := fun y => covariantCurrent A U y b
  have hA := ha.differentiable (by decide) x
  have hB := hb.differentiable (by decide) x
  have hf : DifferentiableAt ℝ f x := covariantCurrent_differentiable U A x a hA
  have hg : DifferentiableAt ℝ g x := covariantCurrent_differentiable U A x b hB
  have hG : (loadedCompactGamma κ (q.form x) (f x) (g x)).det < 0 := hD x
  have hload := loadedCompactAreaDensity_variation T κ q hf hg v hG
  have hc : C.form x = auxKineticValues T κ (loadedCompactGamma κ (q.form x) (f x) (g x)) := rfl
  change dR (fun y => loadedCompactAreaDensity T κ (q.form y) (f y) (g y)) x v =
      dR (fun y => compactKineticDensity
        (auxKineticValues T κ (loadedCompactGamma κ (q.form x) (f x) (g x))) (f y) (g y)) x v +
        (T/(2*Real.sqrt (-(Γ.form x).det)))*gammaVariationCofactor (Γ.form x) (q.direction x v) at hload
  rw [← hc] at hload
  have hrel :
      dR (fun y => compactKineticDensity (C.form y) (f y) (g y)) x v =
        compactKineticDensity (C.direction x v) (f x) (g x) +
          dR (fun y => compactKineticDensity (C.form x) (f y) (g y)) x v := by
    rw [variableKineticDensity_derivative C hf hg v,compactKineticDensity_derivative _ hf hg v]
    ring
  have hField := variableCompact_field_variation U A C w x v a b hA hB hfixa hfixb
  have hBoundary := variableCompact_tangentBoundary_exact U A C w x v a b hA hB
  change dR (fun y => compactKineticDensity (C.form y) (f y) (g y)) x v + _ = _ at hField
  change dR (fun y => loadedCompactAreaDensity T κ (q.form y) (f y) (g y)) x v + _ = _
  linear_combination hload + hField + hBoundary - hrel

def rescaleAuxiliary (b : ℝ) (G : Sym2 ℝ) : Sym2 ℝ :=
  ⟨b*G.tt,b*G.ts,b*G.ss⟩

theorem rescaleAuxiliary_det (b : ℝ) (G : Sym2 ℝ) :
    (rescaleAuxiliary b G).det = b^2*G.det := by
  unfold rescaleAuxiliary SAQG.Foundation.Sym2.det
  ring

theorem rescaleAuxiliary_lorentzian (b : ℝ) (hb : 0 < b) (G : Sym2 ℝ) (hG : G.det < 0) :
    (rescaleAuxiliary b G).det < 0 := by
  rw [rescaleAuxiliary_det]
  exact mul_neg_of_pos_of_neg (pow_pos hb _) hG

theorem auxKineticValues_positive_conformal (T κ b : ℝ) (hb : 0 < b) (G : Sym2 ℝ)
    (hG : G.det < 0) :
    auxKineticValues T κ (rescaleAuxiliary b G) = auxKineticValues T κ G := by
  have hS : Real.sqrt (-(rescaleAuxiliary b G).det) = b*Real.sqrt (-G.det) := by
    rw [rescaleAuxiliary_det,← mul_neg,Real.sqrt_mul (sq_nonneg b),Real.sqrt_sq hb.le]
  have hη : Real.sqrt (-G.det) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.mpr hG)).ne'
  rw [auxKineticValues_regular_explicit _ _ _ (rescaleAuxiliary_lorentzian b hb G hG),
    auxKineticValues_regular_explicit _ _ _ hG,hS]
  have h (z : ℝ) : (T*κ/(b*Real.sqrt (-G.det)))*(b*z) = (T*κ/Real.sqrt (-G.det))*z := by
    field_simp [hb.ne',hη]
  simp only [rescaleAuxiliary,neg_mul,h]

end SAQG.Foundation.WessZumino
