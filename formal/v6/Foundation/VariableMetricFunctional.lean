import Foundation.VariableMetricBracket

/-! Identifies the variable-metric canonical bracket with the
actual weak gradients of the regular integrated Hamiltonian.
The finite endpoint term, including the local WZ shift, is
retained; a genuine sewn endpoint needs additional data. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Set MeasureTheory
open scoped RealInnerProductSpace Topology
namespace SAQG.Foundation.NormalCut

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (D : SmoothCanonicalCut E X) (G : SmoothTargetMetric E)

theorem metricJetVariation_continuousOn (N : SmoothLapse X)
    {F : Type} [TopologicalSpace F] {S : Set F} {z q pc u u' v : F → E}
    (hz : ContinuousOn z S) (hq : ContinuousOn q S) (hp : ContinuousOn pc S)
    (hu : ContinuousOn u S) (hu' : ContinuousOn u' S) (hv : ContinuousOn v S)
    (hR : ∀ x ∈ S, 0 < metricRad G D.tension (z x)
      (mechanicalMomentum D.potential (z x) (q x) (pc x)) (q x)) :
    ContinuousOn (fun x => metricJetVariation G D.tension D.potential D.base N.field
      (z x) (q x) (pc x) (u x) (u' x) (v x)) S := by
  let p := fun x => mechanicalMomentum D.potential (z x) (q x) (pc x)
  let e := fun x => metricEnergy G D.tension (z x) (p x) (q x)
  let n := fun x => N.field (D.base (z x))
  let f := fun x => (n x/e x) • G.raise (z x) (p x)
  have hb : ContinuousOn (fun x => D.potential (z x)) S := D.B_smooth.continuous.comp_continuousOn hz
  have hI : ContinuousOn (fun x => G.raise (z x)) S := G.raise_smooth.continuous.comp_continuousOn hz
  have hG : ContinuousOn (fun x => G.lower (z x)) S := G.lower_smooth.continuous.comp_continuousOn hz
  have hp' : ContinuousOn p S := hp.sub (hb.clm_apply hq)
  have hP := hI.clm_apply hp'
  have hQ := hG.clm_apply hq
  have hr : ContinuousOn (fun x => metricRad G D.tension (z x) (p x) (q x)) S :=
    (hp'.inner hP).add (continuousOn_const.mul (hq.inner hQ))
  have he : ContinuousOn e S := hr.sqrt
  have hne : ∀ x ∈ S, e x ≠ 0 := fun x hx => (metricEnergy_positive G _ _ _ _ (hR x hx)).ne'
  have hbz := D.base.continuous.comp_continuousOn hz
  have hbu := D.base.continuous.comp_continuousOn hu
  have hn : ContinuousOn n S := N.smooth.continuous.comp_continuousOn hbz
  have hf : ContinuousOn f S := (hn.div he hne).smul hP
  have hdB : ContinuousOn (fun x => (fderiv ℝ D.potential (z x)) (u x) (q x)) S :=
    (((D.B_smooth.continuous_fderiv (by decide)).comp_continuousOn hz).clm_apply hu).clm_apply hq
  have hdN : ContinuousOn (fun x => fderiv ℝ N.field (D.base (z x)) (D.base (u x))) S :=
    ((N.smooth.continuous_fderiv (by decide)).comp_continuousOn hbz).clm_apply hbu
  have hdI : ContinuousOn (fun x => (fderiv ℝ G.raise (z x)) (u x) (p x)) S :=
    (((G.raise_smooth.continuous_fderiv (by decide)).comp_continuousOn hz).clm_apply hu).clm_apply hp'
  have hdG : ContinuousOn (fun x => (fderiv ℝ G.lower (z x)) (u x) (q x)) S :=
    (((G.lower_smooth.continuous_fderiv (by decide)).comp_continuousOn hz).clm_apply hu).clm_apply hq
  have hdir : ContinuousOn (fun x => metricDirectional G D.tension (z x) (p x) (q x) (u x)) S :=
    (hp'.inner hdI).add (continuousOn_const.mul (hq.inner hdG))
  have hg : ContinuousOn (fun x => (n x*D.tension^2/e x) • G.lower (z x) (q x) +
      D.potential (z x) (f x)) S :=
    (((hn.mul continuousOn_const).div he hne).smul hQ).add (hb.clm_apply hf)
  have h2 : ∀ x ∈ S, 2*e x ≠ 0 := fun x hx => mul_ne_zero (by norm_num) (hne x hx)
  exact (((he.mul hdN).add ((hn.div (continuousOn_const.mul he) h2).mul hdir)).sub
    (hf.inner hdB)).add (hf.inner hv) |>.add (hg.inner hu')

noncomputable def metricEnergyFunctional (N : SmoothLapse X) (u v : ℝ → E)
    (l r τ : ℝ) : ℝ :=
  ∫ s in l..r, metricJetDensity G D.tension D.potential D.base N.field
    (D.z s+τ • u s) (actualTangent D s+τ • deriv u s) (D.pCan s+τ • v s)

theorem metricEnergyFunctional_actual_jet (N : SmoothLapse X) (u v : ℝ → E)
    (hu : ContDiff ℝ 1 u) (l r τ : ℝ) :
    metricEnergyFunctional D G N u v l r τ =
      ∫ s in l..r, metricJetDensity G D.tension D.potential D.base N.field
        (D.z s+τ • u s) (deriv (fun y => D.z y+τ • u y) s) (D.pCan s+τ • v s) := by
  apply intervalIntegral.integral_congr
  intro s _
  have hZ := (D.z_smooth.differentiable (by decide) s).hasDerivAt
  have hU := (hu.differentiable (by decide) s).hasDerivAt.const_smul τ
  have hd : HasDerivAt (fun y => D.z y + τ • u y) (actualTangent D s+τ • deriv u s) s :=
    hZ.add hU
  simp only [hd.deriv]

theorem metricEnergyFunctional_firstVariation (N : SmoothLapse X) (u v : ℝ → E)
    (hu : ContDiff ℝ 1 u) (hv : Continuous v) (l r : ℝ) (hlr : l ≤ r) :
    HasDerivAt (metricEnergyFunctional D G N u v l r)
      (∫ s in l..r, metricJetVariation G D.tension D.potential D.base N.field
        (D.z s) (actualTangent D s) (D.pCan s) (u s) (deriv u s) (v s)) 0 := by
  obtain ⟨δ,hδ,hreg⟩ := normal_regularTest_exists D u v hu hv l r
  let z := fun p : ℝ × ℝ => D.z p.2+p.1 • u p.2
  let q := fun p : ℝ × ℝ => actualTangent D p.2+p.1 • deriv u p.2
  let pCan := fun p : ℝ × ℝ => D.pCan p.2+p.1 • v p.2
  let F := fun y => metricJetDensity G D.tension D.potential D.base N.field (z y) (q y) (pCan y)
  let F' := fun y => metricJetVariation G D.tension D.potential D.base N.field
      (z y) (q y) (pCan y) (u y.2) (deriv u y.2) (v y.2)
  have huz : Continuous (deriv u) := hu.continuous_deriv (by decide)
  have hz : Continuous z := (D.z_smooth.continuous.comp continuous_snd).add
    (continuous_fst.smul (hu.continuous.comp continuous_snd))
  have hq : Continuous q := ((tangent_contDiff_one D).continuous.comp continuous_snd).add
    (continuous_fst.smul (huz.comp continuous_snd))
  have hp : Continuous pCan := (D.p_smooth.continuous.comp continuous_snd).add
    (continuous_fst.smul (hv.comp continuous_snd))
  have hB := D.B_smooth.continuous.comp hz
  have hP : Continuous (fun y => mechanicalMomentum D.potential (z y) (q y) (pCan y)) :=
    hp.sub (hB.clm_apply hq)
  have hI := G.raise_smooth.continuous.comp hz
  have hG := G.lower_smooth.continuous.comp hz
  have hF : Continuous F :=
    (N.smooth.continuous.comp (D.base.continuous.comp hz)).mul
      (((hP.inner (hI.clm_apply hP)).add (continuous_const.mul (hq.inner (hG.clm_apply hq)))).sqrt)
  have hr (y : ℝ × ℝ) (hy : y ∈ Icc (-δ) δ ×ˢ Icc l r) :
      0 < metricRad G D.tension (z y) (mechanicalMomentum D.potential (z y) (q y) (pCan y)) (q y) :=
    metricRad_pos_of_shellRad_pos G D.tension D.tension_pos _ _ _ (hreg y.1 hy.1 y.2 hy.2)
  have hF' : ContinuousOn F' (Icc (-δ) δ ×ˢ Icc l r) :=
    metricJetVariation_continuousOn D G N hz.continuousOn hq.continuousOn hp.continuousOn
      (hu.continuous.comp continuous_snd).continuousOn (huz.comp continuous_snd).continuousOn
      (hv.comp continuous_snd).continuousOn hr
  have h0 : Continuous (fun s => F' (0,s)) := by
    apply continuousOn_univ.mp
    have h := metricJetVariation_continuousOn D G N (S := Set.univ)
      D.z_smooth.continuous.continuousOn (tangent_contDiff_one D).continuous.continuousOn
      D.p_smooth.continuous.continuousOn hu.continuous.continuousOn
      huz.continuousOn hv.continuousOn (fun s _ => variedMetricRad_pos D G s)
    simpa only [F',z,q,pCan,zero_smul,add_zero] using h
  have H := integral_variation_real_at_zero F F' hF l r δ hlr hδ hF' h0 ?_
  · change HasDerivAt (metricEnergyFunctional D G N u v l r) (∫ s in l..r, F' (0,s)) 0 at H
    simpa only [F',z,q,pCan,zero_smul,add_zero] using H
  · intro τ hτ s hs
    have hzτ : HasDerivAt (fun a : ℝ => D.z s+a • u s) (u s) τ := by
      simpa using ((hasDerivAt_id τ).smul_const (u s)).const_add (D.z s)
    have hqτ : HasDerivAt (fun a : ℝ => actualTangent D s+a • deriv u s) (deriv u s) τ := by
      simpa using ((hasDerivAt_id τ).smul_const (deriv u s)).const_add (actualTangent D s)
    have hpτ : HasDerivAt (fun a : ℝ => D.pCan s+a • v s) (v s) τ := by
      simpa using ((hasDerivAt_id τ).smul_const (v s)).const_add (D.pCan s)
    exact metricJetDensity_hasDerivAt G D.tension D.potential D.base N.field D.B_skew
      (D.B_smooth.differentiable (by decide) _) (N.smooth.differentiable (by decide) _)
      hzτ hqτ hpτ (hr (τ,s) ⟨⟨hτ.1.le,hτ.2.le⟩,hs⟩)

theorem metricEnergyFunctional_weakGradient (N : SmoothLapse X) (u v : ℝ → E)
    (hu : ContDiff ℝ 1 u) (hv : Continuous v) (l r : ℝ) (hlr : l ≤ r) :
    HasDerivAt (metricEnergyFunctional D G N u v l r)
      ((∫ s in l..r, metricCanonicalNormal_q D G N s (u s) + ⟪metricNormalF D G N s,v s⟫) +
        (⟪metricNormalK D G N r,u r⟫-⟪metricNormalK D G N l,u l⟫)) 0 := by
  have h := metricEnergyFunctional_firstVariation D G N u v hu hv l r hlr
  let A := fun s => metricJetR G D.tension D.potential D.base N.field (D.z s)
    (actualTangent D s) (D.pCan s) (u s)
  let B := fun s => ⟪metricNormalF D G N s,v s⟫
  let C := fun s => ⟪metricNormalK D G N s,deriv u s⟫
  let K' := fun s => ⟪deriv (metricNormalK D G N) s,u s⟫
  have hA : Continuous A := by
    have hz := D.z_smooth.continuous
    have hp := (momentum_contDiff_one D).continuous
    have hq := (tangent_contDiff_one D).continuous
    have he := (variedMetricEnergy_contDiff_one D G).continuous
    have hn := (smear_contDiff_one D N).continuous
    have hN := ((N.smooth.continuous_fderiv (by decide)).comp
      (D.base.continuous.comp hz)).clm_apply (D.base.continuous.comp hu.continuous)
    have hB := (((D.B_smooth.continuous_fderiv (by decide)).comp hz).clm_apply hu.continuous).clm_apply hq
    have hI := (((G.raise_smooth.continuous_fderiv (by decide)).comp hz).clm_apply hu.continuous).clm_apply hp
    have hG := (((G.lower_smooth.continuous_fderiv (by decide)).comp hz).clm_apply hu.continuous).clm_apply hq
    have hdir : Continuous (fun s => metricDirectional G D.tension (D.z s) (actualMomentum D s)
        (actualTangent D s) (u s)) :=
      (hp.inner hI).add (continuous_const.mul (hq.inner hG))
    have hF : Continuous (fun s => metricJetF G D.tension D.potential D.base N.field
        (D.z s) (actualTangent D s) (D.pCan s)) := by
      simp_rw [← metricNormalF_is_jet D G N]
      exact hn.smul (metricFzero_contDiff_one D G).continuous
    exact ((he.mul hN).add ((hn.div (continuous_const.mul he)
      (fun s => mul_ne_zero (by norm_num) (variedMetricEnergy_pos D G s).ne')).mul hdir)).sub (hF.inner hB)
  have hF : Continuous (metricNormalF D G N) :=
    (smear_contDiff_one D N).continuous.smul (metricFzero_contDiff_one D G).continuous
  have hiA : IntervalIntegrable A volume l r := hA.intervalIntegrable l r
  have hiB : IntervalIntegrable B volume l r := (hF.inner hv).intervalIntegrable l r
  have hiC : IntervalIntegrable C volume l r :=
    ((metricNormalK_contDiff_one D G N).continuous.inner (hu.continuous_deriv (by decide))).intervalIntegrable l r
  have hiK : IntervalIntegrable K' volume l r :=
    (((metricNormalK_contDiff_one D G N).continuous_deriv (by decide)).inner hu.continuous).intervalIntegrable l r
  have hiAB : IntervalIntegrable (fun s => A s+B s) volume l r := hiA.add hiB
  have hiAK : IntervalIntegrable (fun s => A s-K' s) volume l r := hiA.sub hiK
  simp only [metricJetVariation,← metricNormalF_is_jet D G N,← metricNormalK_is_jet D G N] at h
  change HasDerivAt _ (∫ s in l..r, A s+B s+C s) 0 at h
  change HasDerivAt _ ((∫ s in l..r, A s-K' s+B s)+_) 0
  rw [intervalIntegral.integral_add hiAK hiB,intervalIntegral.integral_sub hiA hiK]
  rw [intervalIntegral.integral_add hiAB hiC,intervalIntegral.integral_add hiA hiB,
    normal_inner_integral_by_parts _ _ (metricNormalK_contDiff_one D G N) hu] at h
  convert h using 1 <;> ring

theorem metricEnergyFunctional_canonical_gradient (N : SmoothLapse X) (u v : ℝ → E)
    (hu : ContDiff ℝ 1 u) (hv : Continuous v) (l r : ℝ) (hlr : l ≤ r)
    (hL : smear D N l = 0) (hR : smear D N r = 0) :
    HasDerivAt (metricEnergyFunctional D G N u v l r)
      (∫ s in l..r, metricCanonicalNormal_q D G N s (u s) + ⟪metricNormalF D G N s,v s⟫) 0 := by
  have h := metricEnergyFunctional_weakGradient D G N u v hu hv l r hlr
  simpa only [metricNormalK,hL,hR,zero_smul,inner_zero_left,sub_zero,add_zero] using h

end SAQG.Foundation.NormalCut
