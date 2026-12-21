import Foundation.AmbientRibbonStressVariation
import Foundation.CompactCoordinateGroupBridge
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Long manuscript lines 591–604. With a genuine curved target field
and a genuine normal-jet variation, the first induced-metric change at
the test point vanishes and the exact amplitude-squared change is
the positive normal Gram. This isolates the principal coefficient
without dropping any background dependence of the target metric. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Set Filter
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def loadedNormalInduced (M : NullTargetMetric E)
    (Y : NullEmbedChart → E) (p : NullEmbedChart) : Sym2 ℝ :=
  nullEmbedMetricGram M Y p

noncomputable def loadedNormalJetGram (M : NullTargetMetric E)
    (Y η : NullEmbedChart → E) (p : NullEmbedChart) : Sym2 ℝ :=
  ⟨M.metric (Y p) (nullEmbedJet η p nullU) (nullEmbedJet η p nullU),
    M.metric (Y p) (nullEmbedJet η p nullU) (nullEmbedJet η p nullV),
    M.metric (Y p) (nullEmbedJet η p nullV) (nullEmbedJet η p nullV)⟩

theorem loadedNormalInduced_exact (M : NullTargetMetric E)
    (Y η : NullEmbedChart → E) (p : NullEmbedChart) (s : ℝ)
    (hY : DifferentiableAt ℝ Y p) (hη : DifferentiableAt ℝ η p)
    (h0 : η p = 0)
    (hNormal : ∀ a b, M.metric (Y p) (nullEmbedJet Y p a) (nullEmbedJet η p b) = 0) :
    loadedNormalInduced M (nullEmbedVariation Y η s) p =
      auxPerturb (loadedNormalInduced M Y p) (loadedNormalJetGram M Y η p) (s^2) := by
  have hFlip (a b : NullEmbedChart) :
      M.metric (Y p) (nullEmbedJet η p a) (nullEmbedJet Y p b) = 0 :=
    (M.symmetric _ _ _).trans (hNormal b a)
  simp only [loadedNormalInduced,nullEmbedMetricGram,loadedNormalJetGram,auxPerturb,
    nullEmbedVariedJet Y η p _ s hY hη,nullEmbedVariation,h0,smul_zero,add_zero,
    map_add,map_smul,nullCLM_add_apply,coordCLM_smul_apply,smul_eq_mul,hNormal,hFlip,mul_zero,zero_add]
  congr 1 <;> ring

noncomputable def loadedNormalAreaDensity (M : NullTargetMetric E) (T : ℝ)
    (Y : NullEmbedChart → E) (p : NullEmbedChart) : ℝ :=
  (-T)*Real.sqrt (-(loadedNormalInduced M Y p).det)

theorem loadedNormalArea_principal_amplitude_limit (M : NullTargetMetric E) (T : ℝ)
    (Y η : NullEmbedChart → E) (p : NullEmbedChart)
    (hY : DifferentiableAt ℝ Y p) (hη : DifferentiableAt ℝ η p)
    (h0 : η p = 0)
    (hNormal : ∀ a b, M.metric (Y p) (nullEmbedJet Y p a) (nullEmbedJet η p b) = 0)
    (hΓ : (loadedNormalInduced M Y p).det < 0) :
    Tendsto (fun s : ℝ => (loadedNormalAreaDensity M T (nullEmbedVariation Y η s) p-
      loadedNormalAreaDensity M T Y p)/s^2)
      (𝓝[≠] (0:ℝ))
      (𝓝 (((-T)/2)*Real.sqrt (-(loadedNormalInduced M Y p).det)*
        auxTrace (loadedNormalInduced M Y p) (loadedNormalJetGram M Y η p))) := by
  let Γ := loadedNormalInduced M Y p
  let H := loadedNormalJetGram M Y η p
  let ρ := Real.sqrt (-Γ.det)
  let F (z : ℝ) := (-T)*Real.sqrt (-(auxPerturb Γ H z).det)
  have hP := auxPerturb_area_hasDerivAt T 0 Γ H
    (show (auxPerturb Γ H 0).det < 0 by rw [auxPerturb_zero]; exact hΓ)
  rw [auxPerturb_zero] at hP
  have hρ : 0 < ρ := Real.sqrt_pos.2 (neg_pos.mpr hΓ)
  have hsq : ρ^2 = -Γ.det := Real.sq_sqrt (neg_nonneg.mpr hΓ.le)
  have he : T/(2*ρ)*auxiliaryCofactor Γ H = ((-T)/2)*ρ*auxTrace Γ H := by
    unfold auxTrace
    have hΓ' : Γ.det = -ρ^2 := by linarith
    rw [hΓ']
    field_simp [hρ.ne'] <;> ring
  change HasDerivAt F (T/(2*ρ)*auxiliaryCofactor Γ H) 0 at hP
  rw [he] at hP
  have hc : ContinuousAt (fun s : ℝ => s^2) 0 := (continuous_id.pow 2).continuousAt
  have hp : Tendsto (fun s : ℝ => s^2) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,?_⟩
    · simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact pow_ne_zero 2 hs
  have hF (s : ℝ) : F (s^2) = loadedNormalAreaDensity M T (nullEmbedVariation Y η s) p := by
    change (-T)*Real.sqrt (-(auxPerturb Γ H (s^2)).det) =
      (-T)*Real.sqrt (-(loadedNormalInduced M (nullEmbedVariation Y η s) p).det)
    rw [loadedNormalInduced_exact M Y η p s hY hη h0 hNormal]
  have hF₀ : F 0 = loadedNormalAreaDensity M T Y p := by
    simp only [F,auxPerturb_zero,Γ,loadedNormalAreaDensity]
  have ht := hP.tendsto_slope.comp hp
  simpa only [Function.comp_def,slope,sub_zero,vsub_eq_sub,smul_eq_mul,div_eq_mul_inv,mul_comm,hF,hF₀] using ht

noncomputable def loadedNormalAffineTest (p : NullEmbedChart) (r : PlaneVector ℝ) (n : E)
    (q : NullEmbedChart) : E :=
  let L := (r.u • ContinuousLinearMap.fst ℝ ℝ ℝ+r.v • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight n
  L (q-p)

theorem loadedNormalAffineTest_zero (p : NullEmbedChart) (r : PlaneVector ℝ) (n : E) :
    loadedNormalAffineTest p r n p = 0 := by simp [loadedNormalAffineTest]

theorem loadedNormalAffineTest_jet (p q a : NullEmbedChart) (r : PlaneVector ℝ) (n : E) :
    nullEmbedJet (loadedNormalAffineTest p r n) q a = (r.u*a.1+r.v*a.2) • n := by
  let L := (r.u • ContinuousLinearMap.fst ℝ ℝ ℝ+r.v • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight n
  have h := L.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const p)
  change fderiv ℝ (L ∘ fun z => id z-p) q a = _
  rw [h.fderiv]
  rfl

theorem loadedNormalAffineTest_diff (p q : NullEmbedChart) (r : PlaneVector ℝ) (n : E) :
    DifferentiableAt ℝ (loadedNormalAffineTest p r n) q := by
  let L := (r.u • ContinuousLinearMap.fst ℝ ℝ ℝ+r.v • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight n
  exact (L.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const p)).differentiableAt

theorem loadedNormalSymbol_is_inverse_metric (M : NullTargetMetric E) (T : ℝ)
    (Y : NullEmbedChart → E) (p : NullEmbedChart)
    (hY : DifferentiableAt ℝ Y p)
    (n : E) (hn : ∀ a, M.metric (Y p) (nullEmbedJet Y p a) n = 0)
    (r : PlaneVector ℝ) (hΓ : (loadedNormalInduced M Y p).det < 0) :
    let Γ := loadedNormalInduced M Y p
    Tendsto (fun s : ℝ =>
      (loadedNormalAreaDensity M T (nullEmbedVariation Y (loadedNormalAffineTest p r n) s) p-
        loadedNormalAreaDensity M T Y p)/s^2)
      (𝓝[≠] (0:ℝ))
      (𝓝 (((-T)/2)*Real.sqrt (-Γ.det)*
        (M.metric (Y p) n n)*((auxiliaryInverse Γ).eval r))) := by
  let η := loadedNormalAffineTest p r n
  let Γ := loadedNormalInduced M Y p
  let m := M.metric (Y p) n n
  have hN (a b : NullEmbedChart) : M.metric (Y p) (nullEmbedJet Y p a) (nullEmbedJet η p b) = 0 := by
    rw [loadedNormalAffineTest_jet]
    simp [map_smul,hn]
  have h := loadedNormalArea_principal_amplitude_limit M T Y η p hY
    (loadedNormalAffineTest_diff p p r n) (loadedNormalAffineTest_zero p r n) hN hΓ
  have hJ : loadedNormalJetGram M Y η p = auxScale m ⟨r.u^2,r.u*r.v,r.v^2⟩ := by
    unfold loadedNormalJetGram
    simp only [η,loadedNormalAffineTest_jet,nullU,nullV,Prod.fst,Prod.snd,mul_one,mul_zero,
      add_zero,zero_add,map_smul,coordCLM_smul_apply,smul_eq_mul,auxScale,m]
    congr 1 <;> ring
  have hTr : auxTrace Γ (loadedNormalJetGram M Y η p) = m*(auxiliaryInverse Γ).eval r := by
    rw [hJ]
    unfold auxTrace auxiliaryCofactor auxiliaryInverse auxScale Sym2.eval
    ring
  change Tendsto _ _ (𝓝 (((-T)/2)*Real.sqrt (-Γ.det)*auxTrace Γ (loadedNormalJetGram M Y η p))) at h
  rw [hTr,← mul_assoc] at h
  exact h

/-- Compare the actual induced metric of the loaded product-map to
the very same ambient ribbon Gram used by the stress variation.
The compact factor is the actual matrix-current pullback, not an
independently stipulated positive two-by-two matrix. -/
theorem loadedNormalInduced_product_matches_ribbon
    (M : NullTargetMetric (StressSpacetime × E)) (g : StressSpacetime → StressCovariant)
    (κ : ℝ) (χ : SmoothSU3 E)
    (hMetric : ∀ x z (v w : StressSpacetime × E),
      M.metric (x,z) v w =
        ambientStressPair (g x) v.1 w.1+κ*cutTracePair (current χ z v.2) (current χ z w.2))
    (X : NullEmbedChart → StressSpacetime) (hX : ContDiff ℝ 2 X)
    (ξ : NullEmbedChart → E) (hξ : ContDiff ℝ 2 ξ) (p : NullEmbedChart) :
    loadedNormalInduced M (fun q => (X q,ξ q)) p =
      ambientRibbonGamma κ g X (pullbackSmoothSU3 χ ξ hξ) p := by
  have hj (a : NullEmbedChart) : nullEmbedJet (fun q => (X q,ξ q)) p a =
      (nullEmbedJet X p a,nullEmbedJet ξ p a) := by
    have h := ((hX.differentiable (by decide) p).hasFDerivAt.prodMk
      (hξ.differentiable (by decide) p).hasFDerivAt).fderiv
    unfold nullEmbedJet
    rw [h]
    rfl
  simp only [loadedNormalInduced,nullEmbedMetricGram,ambientRibbonGamma,loadedCompactGamma,
    ambientStressPullback,hj,hMetric,pullbackSmoothSU3_current] <;> rfl

#print axioms loadedNormalInduced_exact
#print axioms loadedNormalSymbol_is_inverse_metric
#print axioms loadedNormalInduced_product_matches_ribbon

end SAQG.Foundation.WessZumino
