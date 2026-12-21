import Foundation.NullEmbeddingChart
import Foundation.PolyakovMetricElimination
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Derive the genuine target wave-map equation in source null
coordinates from the actual Polyakov embedding action and keep both
boundary derivatives visible before testing the interior residual. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def nullEmbedPolyakovDensity (M : NullTargetMetric E) (T : ℝ)
    (X : NullEmbedChart → E) (p : NullEmbedChart) : ℝ :=
  T*M.metric (X p) (nullEmbedJet X p nullU) (nullEmbedJet X p nullV)

noncomputable def nullEmbedMetricGram (M : NullTargetMetric E)
    (X : NullEmbedChart → E) (p : NullEmbedChart) : Sym2 ℝ :=
  ⟨M.metric (X p) (nullEmbedJet X p nullU) (nullEmbedJet X p nullU),
   M.metric (X p) (nullEmbedJet X p nullU) (nullEmbedJet X p nullV),
   M.metric (X p) (nullEmbedJet X p nullV) (nullEmbedJet X p nullV)⟩

theorem nullEmbedPolyakovDensity_is_auxiliary (M : NullTargetMetric E) (T : ℝ)
    (X : NullEmbedChart → E) (p : NullEmbedChart) :
    polyakovAuxDensity T regularNullAuxiliary (nullEmbedMetricGram M X p) =
      nullEmbedPolyakovDensity M T X p := by
  norm_num [polyakovAuxDensity,regularNullAuxiliary_det,auxTrace,auxiliaryCofactor,
    regularNullAuxiliary,Sym2.det,nullEmbedMetricGram,nullEmbedPolyakovDensity] <;> ring

noncomputable def nullEmbedVariation (X η : NullEmbedChart → E) (t : ℝ) (q : NullEmbedChart) : E :=
  X q+t • η q

theorem nullEmbedVariedJet (X η : NullEmbedChart → E)
    (p a : NullEmbedChart) (t : ℝ) (hX : DifferentiableAt ℝ X p)
    (hη : DifferentiableAt ℝ η p) :
    nullEmbedJet (nullEmbedVariation X η t) p a =
      nullEmbedJet X p a+t • nullEmbedJet η p a := by
  have h := hX.hasFDerivAt.add (hη.hasFDerivAt.const_smul t)
  change fderiv ℝ (X+t • η) p a = _
  rw [h.fderiv]
  rfl

theorem nullEmbedVariation_line (x y : E) :
    HasDerivAt (fun t : ℝ => x+t • y) y 0 := by
  apply (hasDerivAt_const_add_iff x).2
  simpa using (hasDerivAt_id (0:ℝ)).smul_const y

noncomputable def nullEmbedMetricFirstVariation (M : NullTargetMetric E)
    (X η : NullEmbedChart → E) (p : NullEmbedChart) : ℝ :=
  fderiv ℝ M.metric (X p) (η p) (nullEmbedJet X p nullU) (nullEmbedJet X p nullV) +
    M.metric (X p) (nullEmbedJet η p nullU) (nullEmbedJet X p nullV) +
    M.metric (X p) (nullEmbedJet X p nullU) (nullEmbedJet η p nullV)

theorem nullEmbedPolyakovDensity_actual_derivative (M : NullTargetMetric E)
    (T : ℝ) (X η : NullEmbedChart → E) (p : NullEmbedChart)
    (hX : DifferentiableAt ℝ X p) (hη : DifferentiableAt ℝ η p) :
    HasDerivAt (fun t => nullEmbedPolyakovDensity M T (nullEmbedVariation X η t) p)
      (T*nullEmbedMetricFirstVariation M X η p) 0 := by
  let Y (t : ℝ) : E := X p+t • η p
  have hY : HasDerivAt Y (η p) 0 := nullEmbedVariation_line (X p) (η p)
  have hm := (M.smooth.differentiable (by decide) (X p)).hasFDerivAt
  have h0 : X p = Y 0 := by simp [Y]
  have hc₀ := HasFDerivAt.comp_hasDerivAt_of_eq (f := Y) (l := M.metric) (0:ℝ) hm hY h0
  have hc : HasDerivAt (fun t : ℝ => M.metric (X p+t • η p))
      (fderiv ℝ M.metric (X p) (η p)) 0 := by
    simpa only [Y,Function.comp_def] using hc₀
  have hLeft := nullEmbedVariation_line (nullEmbedJet X p nullU) (nullEmbedJet η p nullU)
  have hRight := nullEmbedVariation_line (nullEmbedJet X p nullV) (nullEmbedJet η p nullV)
  have hp := (hc.clm_apply hLeft).clm_apply hRight
  have hP : HasDerivAt (fun t : ℝ => M.metric (X p+t • η p)
      (nullEmbedJet X p nullU+t • nullEmbedJet η p nullU)
      (nullEmbedJet X p nullV+t • nullEmbedJet η p nullV))
      (nullEmbedMetricFirstVariation M X η p) 0 := by
    simpa only [Function.comp_def,nullEmbedMetricFirstVariation,zero_smul,add_zero,nullCLM_add_apply] using hp
  have hEq : (fun t => nullEmbedPolyakovDensity M T (nullEmbedVariation X η t) p) =
      (fun t => T*M.metric (X p+t • η p)
      (nullEmbedJet X p nullU+t • nullEmbedJet η p nullU)
      (nullEmbedJet X p nullV+t • nullEmbedJet η p nullV)) := by
    funext t
    simp only [nullEmbedPolyakovDensity,nullEmbedVariedJet X η p _ t hX hη,nullEmbedVariation]
  rw [hEq]
  exact HasDerivAt.const_mul T hP

noncomputable def nullEmbedBoundaryDivergence (M : NullTargetMetric E)
    (X η : NullEmbedChart → E) (p : NullEmbedChart) : ℝ :=
  dR (fun q => M.metric (X q) (η q) (nullEmbedJet X q nullV)) p nullU +
    dR (fun q => M.metric (X q) (nullEmbedJet X q nullU) (η q)) p nullV

theorem nullEmbedPolyakovDensity_variation_with_boundary (M : NullTargetMetric E)
    (T : ℝ) (X η : NullEmbedChart → E) (p : NullEmbedChart)
    (hX : ContDiff ℝ 2 X) (hη : DifferentiableAt ℝ η p) :
    HasDerivAt (fun t => nullEmbedPolyakovDensity M T (nullEmbedVariation X η t) p)
      (T*nullEmbedBoundaryDivergence M X η p -
        2*T*M.metric (X p) (η p) (nullEmbedCov M X (fun q => nullEmbedJet X q nullU) p nullV)) 0 := by
  have hXd := hX.differentiable (by decide) p
  have hU := (nullEmbedJet_contDiff X hX nullU).differentiable (by decide) p
  have hV := (nullEmbedJet_contDiff X hX nullV).differentiable (by decide) p
  have hEq : T*nullEmbedMetricFirstVariation M X η p =
      T*nullEmbedBoundaryDivergence M X η p -
        2*T*M.metric (X p) (η p) (nullEmbedCov M X (fun q => nullEmbedJet X q nullU) p nullV) := by
    unfold nullEmbedBoundaryDivergence nullEmbedMetricFirstVariation
    rw [nullMetricPair_derivative M X η _ p nullU hXd hη hV,
      nullMetricPair_derivative M X _ η p nullV hXd hU hη,
      M.compatible,
      M.torsionFree (X p) (η p) (nullEmbedJet X p nullU),
      M.torsionFree (X p) (η p) (nullEmbedJet X p nullV),
      nullEmbedCov_mixed M X hX p nullU nullV,
      M.symmetric (X p) (nullEmbedCov M X (fun q => nullEmbedJet X q nullU) p nullV) (η p)]
    simp only [nullEmbedCov,map_add,nullCLM_add_apply]
    ring
  rw [← hEq]
  exact nullEmbedPolyakovDensity_actual_derivative M T X η p hXd hη

theorem nullEmbedPolyakov_stationary_iff_wave (M : NullTargetMetric E)
    (T : ℝ) (hT : T ≠ 0) (X : NullEmbedChart → E) (p : NullEmbedChart)
    (hX : ContDiff ℝ 2 X) :
    (∀ η : NullEmbedChart → E, DifferentiableAt ℝ η p →
      HasDerivAt (fun t => nullEmbedPolyakovDensity M T (nullEmbedVariation X η t) p)
        (T*nullEmbedBoundaryDivergence M X η p) 0) ↔
      nullEmbedCov M X (fun q => nullEmbedJet X q nullU) p nullV = 0 := by
  constructor
  · intro hs
    apply M.nondegenerate (X p)
    intro v
    let η : NullEmbedChart → E := fun _ => v
    have hη : DifferentiableAt ℝ η p := differentiableAt_const v
    have he := (nullEmbedPolyakovDensity_variation_with_boundary M T X η p hX hη).unique (hs η hη)
    have hv : (2*T)*M.metric (X p) v
        (nullEmbedCov M X (fun q => nullEmbedJet X q nullU) p nullV) = 0 := by
      change T*nullEmbedBoundaryDivergence M X η p - 2*T*M.metric (X p) v
        (nullEmbedCov M X (fun q => nullEmbedJet X q nullU) p nullV) =
        T*nullEmbedBoundaryDivergence M X η p at he
      linarith
    exact (mul_eq_zero.mp hv).resolve_left (mul_ne_zero (by norm_num) hT)
  · intro hw η hη
    simpa only [hw,map_zero,mul_zero,sub_zero] using
      nullEmbedPolyakovDensity_variation_with_boundary M T X η p hX hη

/-- In this genuine null chart, both source constraints propagate from
the actual two initial coordinate lines, using the Euler equation just
derived from the Polyakov embedding density and the compact on-shell
equation. This is a propagation theorem, not local existence. -/
theorem actualNullPolyakov_constraints_from_initial_lines (M : NullTargetMetric E)
    (X : NullEmbedChart → E) (hX : ContDiff ℝ 2 X) (U : SmoothSU3 NullEmbedChart)
    (T κ k ℏ : ℝ) (hT : T ≠ 0) (hTκ : T*κ = k*ℏ/(4*Real.pi)) (hload : T*κ ≠ 0)
    (hStation : ∀ p η, DifferentiableAt ℝ η p →
      HasDerivAt (fun t => nullEmbedPolyakovDensity M T (nullEmbedVariation X η t) p)
        (T*nullEmbedBoundaryDivergence M X η p) 0)
    (hCompact : ∀ p, localCompactFieldCoefficient U ungaugedChart (auxKineticValues T κ regularNullAuxiliary)
      (k*ℏ/(12*Real.pi)) p nullU nullV = 0)
    (u₀ v₀ : ℝ)
    (hU : ∀ u : ℝ, nullEmbeddingLoadedConstraint M X U T κ nullU (u,v₀) = 0)
    (hV : ∀ v : ℝ, nullEmbeddingLoadedConstraint M X U T κ nullV (u₀,v) = 0)
    (p : NullEmbedChart) :
    nullEmbeddingSquare M X nullU p = -(compactNullFlux U (T*κ) nullU p/T) ∧
      nullEmbeddingSquare M X nullV p = -(compactNullFlux U (T*κ) nullV p/T) := by
  have hEmb (q : NullEmbedChart) : nullEmbedCov M X (fun w => nullEmbedJet X w nullU) q nullV = 0 :=
    (nullEmbedPolyakov_stationary_iff_wave M T hT X q hX).mp (hStation q)
  have hConst := actualNullEmbeddingConstraints_constant_on_chart M X hX U T κ k ℏ
    hTκ hload hEmb hCompact
  have hu : nullEmbeddingLoadedConstraint M X U T κ nullU p = 0 :=
    (hConst.1 p.1 p.2 v₀).trans (hU p.1)
  have hv : nullEmbeddingLoadedConstraint M X U T κ nullV p = 0 :=
    (hConst.2 p.1 u₀ p.2).trans (hV p.2)
  exact ⟨eq_neg_of_add_eq_zero_left hu,eq_neg_of_add_eq_zero_left hv⟩

#print axioms nullEmbedPolyakov_stationary_iff_wave
#print axioms actualNullPolyakov_constraints_from_initial_lines

end SAQG.Foundation.WessZumino
