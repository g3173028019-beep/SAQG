import Foundation.LoadedCompactEuler

/-! The actual loaded Euler term agrees with the open chiral bulk
only on the appropriate conformal-null sheet. At a genuine loaded
boundary one still has to match the outward compact and topological
current against an independent boundary action; the manuscript
does not choose a global WZ boundary trivialization. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

theorem loadedCompactGamma_regularNull (κ : ℝ) (q : Sym2 ℝ) (L R : Mat3)
    (hu : q.tt + κ*cutTracePair L L = 0) (hv : q.ss+κ*cutTracePair R R = 0)
    (hcross : cutTracePair L R = 0) :
    loadedCompactGamma κ q L R = rescaleAuxiliary (-q.ts) regularNullAuxiliary := by
  simp [loadedCompactGamma,rescaleAuxiliary,regularNullAuxiliary,hu,hv,hcross]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem variableCompactFieldCoefficient_constant (U : SmoothSU3 E) (A : ChartConnection E)
    (C : C1FaceCoefficients E) (c : Sym2 ℝ) (hC : ∀ y, C.form y = c)
    (w : ℝ) (x a b : E) :
    variableCompactFieldCoefficient U A C w x a b = localCompactFieldCoefficient U A c w x a b := by
  have h₁ : variableFaceMomentum U A C a b = faceMomentumAlong U A c a b := by
    funext y
    unfold variableFaceMomentum faceMomentumAlong
    rw [hC]
  have h₂ : variableFaceMomentum U A C.swap b a =
      faceMomentumAlong U A (swapFaceCoefficients c) b a := by
    funext y
    unfold variableFaceMomentum faceMomentumAlong
    change compactKineticMomentum (swapFaceCoefficients (C.form y)) _ _ = _
    rw [hC]
  unfold variableCompactFieldCoefficient localCompactFieldCoefficient variableFaceKineticCovDiv
    faceKineticCovDiv
  rw [h₁,h₂]

/-- Source 461–477 and 645–649: the loaded metric itself, not merely
an unrelated auxiliary chart, yields the true null compact coefficient
when its two diagonal constraints and cross-free Cartan source hold. -/
theorem loadedCompactChiralFlux_onShell (T κ k ℏ : ℝ) (q : C1FaceCoefficients E)
    (U : SmoothSU3 E) (a b x : E)
    (hcal : T*κ = k*ℏ/(4*Real.pi)) (hload : T*κ ≠ 0)
    (hu : ∀ y, (q.form y).tt+κ*cutTracePair (current U y a) (current U y a) = 0)
    (hv : ∀ y, (q.form y).ss+κ*cutTracePair (current U y b) (current U y b) = 0)
    (hcross : ∀ y, cutTracePair (current U y a) (current U y b) = 0)
    (hneg : ∀ y, (q.form y).ts < 0)
    (hD : ∀ y, ((loadedCompactGammaField κ q U ungaugedChart a b
      (contDiff_const : ContDiff ℝ 1 (fun _ : E => (0:Mat3))) contDiff_const).form y).det < 0)
    (hE : variableCompactFieldCoefficient U ungaugedChart
      (auxiliaryCompactCoefficients T κ (loadedCompactGammaField κ q U ungaugedChart a b
        (contDiff_const : ContDiff ℝ 1 (fun _ : E => (0:Mat3))) contDiff_const) hD)
      (k*ℏ/(12*Real.pi)) x a b = 0) :
    dcurrent U x b a = 0 ∧
      dR (compactNullFlux U (T*κ) a) x b = 0 ∧
      dR (compactNullFlux U (T*κ) b) x a = 0 := by
  let Γ := loadedCompactGammaField κ q U ungaugedChart a b
    (contDiff_const : ContDiff ℝ 1 (fun _ : E => (0:Mat3))) contDiff_const
  let C := auxiliaryCompactCoefficients T κ Γ hD
  have hΓ (y : E) : Γ.form y = rescaleAuxiliary (-(q.form y).ts) regularNullAuxiliary := by
    change loadedCompactGamma κ (q.form y) (covariantCurrent ungaugedChart U y a)
      (covariantCurrent ungaugedChart U y b) = _
    rw [ungauged_covariantCurrent,ungauged_covariantCurrent]
    exact loadedCompactGamma_regularNull κ (q.form y) _ _ (hu y) (hv y) (hcross y)
  have hC (y : E) : C.form y = auxKineticValues T κ regularNullAuxiliary := by
    change auxKineticValues T κ (Γ.form y) = _
    rw [hΓ,auxKineticValues_positive_conformal T κ _ (neg_pos.mpr (hneg y)) _
      (by rw [regularNullAuxiliary_det]; norm_num)]
  have he : localCompactFieldCoefficient U ungaugedChart (auxKineticValues T κ regularNullAuxiliary)
      (k*ℏ/(12*Real.pi)) x a b = 0 := by
    rw [← variableCompactFieldCoefficient_constant U ungaugedChart C _ hC]
    exact hE
  exact ungauged_actualNullFlux_onShell U T κ k ℏ hcal hload x a b he

theorem variableFaceMomentum_mem_su3 (U : SmoothSU3 E) (A : SpecialUnitaryConnection E)
    (C : C1FaceCoefficients E) (a b x : E) :
    variableFaceMomentum U A.chart C a b x ∈ su3SourceSpace :=
  su3SourceSpace.add_mem
    (su3SourceSpace.smul_mem _ (covariantCurrent_mem_su3SourceSpace U A x a))
    (su3SourceSpace.smul_mem _ (covariantCurrent_mem_su3SourceSpace U A x b))

theorem variableCompactBoundarySpace_mem_su3 (U : SmoothSU3 E) (A : SpecialUnitaryConnection E)
    (C : C1FaceCoefficients E) (w : ℝ) (a b x : E) :
    variableCompactBoundarySpace U A.chart C w a b x ∈ su3SourceSpace := by
  apply su3SourceSpace.add_mem (variableFaceMomentum_mem_su3 U A C.swap b a x)
  apply su3SourceSpace.smul_mem
  unfold faceCompensatorN
  exact su3SourceSpace.add_mem (connection_mem_su3SourceSpace A x a)
    (su3SourceSpace_ad (inverseGauge U) x (connection_mem_su3SourceSpace A x a))

/-- Necessary and sufficient local stationarity under an independent
diagonal compact test, keeping the separately supplied boundary-action
covector S. No free-boundary law or reflection rule is prescribed. -/
theorem loadedCompact_boundary_stationary_iff (U : SmoothSU3 E) (A : SpecialUnitaryConnection E)
    (T κ w : ℝ) (q : C1FaceCoefficients E) (a b x : E)
    (ha : ContDiff ℝ 1 (fun y => A.chart y a)) (hb : ContDiff ℝ 1 (fun y => A.chart y b))
    (hD : ∀ y, ((loadedCompactGammaField κ q U A.chart a b ha hb).form y).det < 0)
    (S : Mat3) (hS : S ∈ su3SourceSpace) :
    let Γ := loadedCompactGammaField κ q U A.chart a b ha hb
    let C := auxiliaryCompactCoefficients T κ Γ hD
    let B := variableCompactBoundarySpace U A.chart C w a b x
    (∀ η ∈ su3SourceSpace, cutTracePair B η + cutTracePair S η = 0) ↔ B+S = 0 := by
  dsimp only
  let B := variableCompactBoundarySpace U A.chart
    (auxiliaryCompactCoefficients T κ (loadedCompactGammaField κ q U A.chart a b ha hb) hD)
    w a b x
  have hB : B ∈ su3SourceSpace := variableCompactBoundarySpace_mem_su3 U A _ w a b x
  change (∀ η ∈ su3SourceSpace, cutTracePair B η + cutTracePair S η = 0) ↔ B+S=0
  simp only [← cutTracePair_add_left]
  constructor
  · intro h
    have hBS := su3SourceSpace.add_mem hB hS
    exact cutTracePair_self_zero_of_su3 hBS (h (B+S) hBS)
  · intro hz η _
    simp [hz,cutTracePair]

end SAQG.Foundation.WessZumino
