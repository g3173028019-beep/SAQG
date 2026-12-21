import Foundation.ChiralCompactFlux
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! main.tex 458–472. Genuine metric-compatible target covariant jet
in a flat (u,v) auxiliary coordinate chart, with no positivity assumption
on the ambient metric. The derived flux transport of the embedding is
coupled to the already checked compact null flux, not assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

abbrev NullEmbedChart := ℝ × ℝ

def nullU : NullEmbedChart := (1,0)
def nullV : NullEmbedChart := (0,1)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure NullTargetMetric (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  metric : E → E →L[ℝ] E →L[ℝ] ℝ
  conn : E → E →L[ℝ] E →L[ℝ] E
  smooth : ContDiff ℝ 1 metric
  symmetric : ∀ x u v, metric x u v = metric x v u
  nondegenerate : ∀ x u, (∀ v, metric x v u = 0) → u = 0
  torsionFree : ∀ x u v, conn x u v = conn x v u
  compatible : ∀ x a u v, fderiv ℝ metric x a u v =
    metric x (conn x a u) v + metric x u (conn x a v)

theorem nullCLM_add_apply {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f g : A →L[ℝ] B) (x : A) :
    (f+g) x = f x+g x := rfl

noncomputable def nullEmbedJet (Y : NullEmbedChart → E) (p a : NullEmbedChart) : E :=
  fderiv ℝ Y p a

noncomputable def nullEmbedCov (M : NullTargetMetric E) (X Y : NullEmbedChart → E)
    (p a : NullEmbedChart) : E :=
  nullEmbedJet Y p a + M.conn (X p) (nullEmbedJet X p a) (Y p)

theorem nullEmbedJet_contDiff (Y : NullEmbedChart → E) (hY : ContDiff ℝ 2 Y)
    (a : NullEmbedChart) : ContDiff ℝ 1 (fun p => nullEmbedJet Y p a) :=
  (ContinuousLinearMap.apply ℝ E a).contDiff.comp (hY.fderiv_right (by decide))

theorem nullEmbedMixedJet (Y : NullEmbedChart → E) (hY : ContDiff ℝ 2 Y)
    (p a b : NullEmbedChart) :
    nullEmbedJet (fun q => nullEmbedJet Y q b) p a = fderiv ℝ (fderiv ℝ Y) p a b := by
  let L := ContinuousLinearMap.apply ℝ E b
  have hD : DifferentiableAt ℝ (fderiv ℝ Y) p :=
    (hY.fderiv_right (m := 1) (by decide)).differentiable (by decide) p
  change fderiv ℝ (L ∘ fderiv ℝ Y) p a = _
  rw [(L.hasFDerivAt.comp p hD.hasFDerivAt).fderiv]
  rfl

theorem nullEmbedCov_mixed (M : NullTargetMetric E) (X : NullEmbedChart → E)
    (hX : ContDiff ℝ 2 X) (p a b : NullEmbedChart) :
    nullEmbedCov M X (fun q => nullEmbedJet X q b) p a =
      nullEmbedCov M X (fun q => nullEmbedJet X q a) p b := by
  unfold nullEmbedCov
  rw [nullEmbedMixedJet X hX,nullEmbedMixedJet X hX]
  rw [hX.contDiffAt.isSymmSndFDerivAt (by simp) a b,M.torsionFree]

theorem nullMetricPair_derivative (M : NullTargetMetric E)
    (X Y Z : NullEmbedChart → E) (p a : NullEmbedChart)
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) (hZ : DifferentiableAt ℝ Z p) :
    dR (fun q => M.metric (X q) (Y q) (Z q)) p a =
      M.metric (X p) (nullEmbedCov M X Y p a) (Z p) +
        M.metric (X p) (Y p) (nullEmbedCov M X Z p a) := by
  have hM := (M.smooth.differentiable (by decide) (X p)).hasFDerivAt.comp p hX.hasFDerivAt
  have hp := (hM.clm_apply hY.hasFDerivAt).clm_apply hZ.hasFDerivAt
  change fderiv ℝ (fun q => ((M.metric ∘ X) q) (Y q) (Z q)) p a = _
  rw [hp.fderiv]
  change M.metric (X p) (Y p) (fderiv ℝ Z p a) +
      (M.metric (X p) (fderiv ℝ Y p a) (Z p) +
        fderiv ℝ M.metric (X p) (fderiv ℝ X p a) (Y p) (Z p)) = _
  rw [M.compatible]
  simp only [nullEmbedCov,nullEmbedJet,map_add,nullCLM_add_apply]
  ring

noncomputable def nullEmbeddingSquare (M : NullTargetMetric E) (X : NullEmbedChart → E)
    (a p : NullEmbedChart) : ℝ := M.metric (X p) (nullEmbedJet X p a) (nullEmbedJet X p a)

theorem nullEmbeddingSquare_derivative (M : NullTargetMetric E) (X : NullEmbedChart → E)
    (hX : ContDiff ℝ 2 X) (p a b : NullEmbedChart) :
    dR (nullEmbeddingSquare M X a) p b =
      2*M.metric (X p) (nullEmbedJet X p a)
        (nullEmbedCov M X (fun q => nullEmbedJet X q a) p b) := by
  have h := (nullEmbedJet_contDiff X hX a).differentiable (by decide) p
  unfold nullEmbeddingSquare
  rw [nullMetricPair_derivative M X _ _ p b (hX.differentiable (by decide) p) h h,
      M.symmetric (X p) (nullEmbedCov M X (fun q => nullEmbedJet X q a) p b)
        (nullEmbedJet X p a)]
  ring

noncomputable def nullEmbeddingLoadedConstraint (M : NullTargetMetric E) (X : NullEmbedChart → E)
    (U : SmoothSU3 NullEmbedChart) (T κ : ℝ) (a p : NullEmbedChart) : ℝ :=
  nullEmbeddingSquare M X a p + compactNullFlux U (T*κ) a p / T

theorem nullEmbeddingSquare_diff (M : NullTargetMetric E) (X : NullEmbedChart → E)
    (hX : ContDiff ℝ 2 X) (a p : NullEmbedChart) :
    DifferentiableAt ℝ (nullEmbeddingSquare M X a) p := by
  have h1 : DifferentiableAt ℝ (fun q => nullEmbedJet X q a) p :=
    (nullEmbedJet_contDiff X hX a).differentiable (by decide) p
  have h2 := (M.smooth.differentiable (by decide) (X p)).comp p (hX.differentiable (by decide) p)
  exact (h2.clm_apply h1).clm_apply h1

theorem actualCompactNullFlux_diff (U : SmoothSU3 NullEmbedChart) (σ : ℝ) (a p : NullEmbedChart) :
    DifferentiableAt ℝ (compactNullFlux U σ a) p := by
  have h := (current_contDiff_one U a).differentiable (by decide) p
  exact (cutTracePair_diff h h).const_mul σ

theorem nullEmbeddingLoadedConstraint_diff (M : NullTargetMetric E) (X : NullEmbedChart → E)
    (hX : ContDiff ℝ 2 X) (U : SmoothSU3 NullEmbedChart) (T κ : ℝ) (a p : NullEmbedChart) :
    DifferentiableAt ℝ (nullEmbeddingLoadedConstraint M X U T κ a) p := by
  have he : nullEmbeddingLoadedConstraint M X U T κ a =
      fun q => nullEmbeddingSquare M X a q+T⁻¹*compactNullFlux U (T*κ) a q := by
    funext q
    simp [nullEmbeddingLoadedConstraint,div_eq_mul_inv,mul_comm]
  rw [he]
  exact (nullEmbeddingSquare_diff M X hX a p).add ((actualCompactNullFlux_diff U (T*κ) a p).const_mul T⁻¹)

theorem actualNullEmbeddingConstraints_propagate (M : NullTargetMetric E) (X : NullEmbedChart → E)
    (hX : ContDiff ℝ 2 X) (U : SmoothSU3 NullEmbedChart)
    (T κ k ℏ : ℝ) (hTκ : T*κ = k*ℏ/(4*Real.pi)) (hload : T*κ ≠ 0) (p : NullEmbedChart)
    (hEmb : nullEmbedCov M X (fun q => nullEmbedJet X q nullU) p nullV = 0)
    (hCompact : localCompactFieldCoefficient U ungaugedChart (auxKineticValues T κ regularNullAuxiliary)
      (k*ℏ/(12*Real.pi)) p nullU nullV = 0) :
    dR (nullEmbeddingLoadedConstraint M X U T κ nullU) p nullV = 0 ∧
      dR (nullEmbeddingLoadedConstraint M X U T κ nullV) p nullU = 0 := by
  obtain ⟨_,hPhiU,hPhiV⟩ :=
    ungauged_actualNullFlux_onShell U T κ k ℏ hTκ hload p nullU nullV hCompact
  have hEmb' : nullEmbedCov M X (fun q => nullEmbedJet X q nullV) p nullU = 0 :=
    (nullEmbedCov_mixed M X hX p nullU nullV).trans hEmb
  have hSum (a b : NullEmbedChart) :
      dR (nullEmbeddingLoadedConstraint M X U T κ a) p b =
        dR (nullEmbeddingSquare M X a) p b + dR (compactNullFlux U (T*κ) a) p b / T := by
    let h := actualCompactNullFlux_diff U (T*κ) a p
    have he : nullEmbeddingLoadedConstraint M X U T κ a =
        fun q => nullEmbeddingSquare M X a q+T⁻¹*compactNullFlux U (T*κ) a q := by
      funext q
      simp [nullEmbeddingLoadedConstraint,div_eq_mul_inv,mul_comm]
    rw [he,dR_add (nullEmbeddingSquare_diff M X hX a p) (h.const_mul T⁻¹),dR_const_mul T⁻¹ h]
    simp [div_eq_mul_inv,mul_comm]
  constructor
  · rw [hSum,nullEmbeddingSquare_derivative M X hX,hEmb,hPhiU]
    simp
  · rw [hSum,nullEmbeddingSquare_derivative M X hX,hEmb',hPhiV]
    simp

theorem actualNullEmbeddingConstraints_constant_on_chart (M : NullTargetMetric E)
    (X : NullEmbedChart → E) (hX : ContDiff ℝ 2 X) (U : SmoothSU3 NullEmbedChart)
    (T κ k ℏ : ℝ) (hTκ : T*κ = k*ℏ/(4*Real.pi)) (hload : T*κ ≠ 0)
    (hEmb : ∀ p, nullEmbedCov M X (fun q => nullEmbedJet X q nullU) p nullV = 0)
    (hCompact : ∀ p, localCompactFieldCoefficient U ungaugedChart (auxKineticValues T κ regularNullAuxiliary)
      (k*ℏ/(12*Real.pi)) p nullU nullV = 0) :
    (∀ (u v₀ v₁ : ℝ), nullEmbeddingLoadedConstraint M X U T κ nullU (u,v₀) =
      nullEmbeddingLoadedConstraint M X U T κ nullU (u,v₁)) ∧
    (∀ (u₀ u₁ v : ℝ), nullEmbeddingLoadedConstraint M X U T κ nullV (u₀,v) =
      nullEmbeddingLoadedConstraint M X U T κ nullV (u₁,v)) := by
  have hAll (p : NullEmbedChart) := actualNullEmbeddingConstraints_propagate M X hX U T κ k ℏ
    hTκ hload p (hEmb p) (hCompact p)
  constructor
  · intro u v₀ v₁
    have hLine (v : ℝ) : HasDerivAt (fun w : ℝ => (u,w)) nullV v := by
      simpa [nullV] using (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
    have hConst (v : ℝ) : HasDerivAt (fun w : ℝ => nullEmbeddingLoadedConstraint M X U T κ nullU (u,w)) 0 v := by
      have h := (nullEmbeddingLoadedConstraint_diff M X hX U T κ nullU (u,v)).hasFDerivAt.comp_hasDerivAt v (hLine v)
      change HasDerivAt _ (dR (nullEmbeddingLoadedConstraint M X U T κ nullU) (u,v) nullV) v at h
      rw [(hAll (u,v)).1] at h
      exact h
    exact is_const_of_deriv_eq_zero (fun v => (hConst v).differentiableAt) (fun v => (hConst v).deriv) v₀ v₁
  · intro u₀ u₁ v
    have hLine (u : ℝ) : HasDerivAt (fun w : ℝ => (w,v)) nullU u := by
      simpa [nullU] using (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
    have hConst (u : ℝ) : HasDerivAt (fun w : ℝ => nullEmbeddingLoadedConstraint M X U T κ nullV (w,v)) 0 u := by
      have h := (nullEmbeddingLoadedConstraint_diff M X hX U T κ nullV (u,v)).hasFDerivAt.comp_hasDerivAt u (hLine u)
      change HasDerivAt _ (dR (nullEmbeddingLoadedConstraint M X U T κ nullV) (u,v) nullU) u at h
      rw [(hAll (u,v)).2] at h
      exact h
    exact is_const_of_deriv_eq_zero (fun u => (hConst u).differentiableAt) (fun u => (hConst u).deriv) u₀ u₁

#print axioms actualNullEmbeddingConstraints_propagate
#print axioms actualNullEmbeddingConstraints_constant_on_chart

end SAQG.Foundation.WessZumino
