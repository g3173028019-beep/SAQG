import Foundation.NormalCanonicalBracket
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The weak gradients used in the normal bracket are the actual
derivatives of the integrated Hamiltonian along smooth canonical
test variations. The WZ corner is retained exactly and vanishes
only for the stated endpoint lapse restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
namespace SAQG.Foundation.NormalCut

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem normalJetVariation_continuousOn (D : SmoothCanonicalCut E X) (N : SmoothLapse X)
    {F : Type} [TopologicalSpace F] {S : Set F} {z q pc u u' v : F → E}
    (hz : ContinuousOn z S) (hq : ContinuousOn q S) (hp : ContinuousOn pc S)
    (hu : ContinuousOn u S) (hu' : ContinuousOn u' S) (hv : ContinuousOn v S)
    (hR : ∀ x ∈ S, 0 < shellRad D.tension (mechanicalMomentum D.potential (z x) (q x) (pc x)) (q x)) :
    ContinuousOn (fun x => normalJetVariation D.tension D.potential D.base N.field
      (z x) (q x) (pc x) (u x) (u' x) (v x)) S := by
  let p := fun x => mechanicalMomentum D.potential (z x) (q x) (pc x)
  let e := fun x => shellEnergy D.tension (p x) (q x)
  let n := fun x => N.field (D.base (z x))
  let f := fun x => (n x/e x) • p x
  have hb : ContinuousOn (fun x => D.potential (z x)) S := D.B_smooth.continuous.comp_continuousOn hz
  have hBf : ContinuousOn p S := hp.sub (hb.clm_apply hq)
  have hr : ContinuousOn (fun x => shellRad D.tension (p x) (q x)) S :=
    (hBf.inner hBf).add (continuousOn_const.mul (hq.inner hq))
  have he : ContinuousOn e S := hr.sqrt
  have hne : ∀ x ∈ S, e x ≠ 0 := fun x hx => (shellEnergy_pos _ _ _ (hR x hx)).ne'
  have hbz : ContinuousOn (fun x => D.base (z x)) S := D.base.continuous.comp_continuousOn hz
  have hbu : ContinuousOn (fun x => D.base (u x)) S := D.base.continuous.comp_continuousOn hu
  have hn : ContinuousOn n S := N.smooth.continuous.comp_continuousOn hbz
  have hf : ContinuousOn f S := (hn.div he hne).smul hBf
  have hdB : ContinuousOn (fun x => (fderiv ℝ D.potential (z x)) (u x) (q x)) S :=
    (((D.B_smooth.continuous_fderiv (by decide)).comp_continuousOn hz).clm_apply hu).clm_apply hq
  have hdN : ContinuousOn (fun x => fderiv ℝ N.field (D.base (z x)) (D.base (u x))) S :=
    ((N.smooth.continuous_fderiv (by decide)).comp_continuousOn hbz).clm_apply hbu
  have hg : ContinuousOn (fun x => (n x*D.tension^2/e x) • q x + D.potential (z x) (f x)) S :=
    (((hn.mul continuousOn_const).div he hne).smul hq).add (hb.clm_apply hf)
  exact ((he.mul hdN).sub (hf.inner hdB)).add (hf.inner hv) |>.add (hg.inner hu')

theorem integral_variation_real_at_zero (F F' : ℝ × ℝ → ℝ) (hF : Continuous F)
    (l r δ : ℝ) (hlr : l ≤ r) (hδ : 0 < δ)
    (hF' : ContinuousOn F' (Icc (-δ) δ ×ˢ Icc l r))
    (h0 : Continuous (fun s => F' (0,s)))
    (hd : ∀ τ ∈ Ioo (-δ) δ, ∀ s ∈ Icc l r,
      HasDerivAt (fun u : ℝ => F (u,s)) (F' (τ,s)) τ) :
    HasDerivAt (fun τ => ∫ s in l..r, F (τ,s)) (∫ s in l..r, F' (0,s)) 0 := by
  let μ : Measure ℝ := volume.restrict (Ioc l r)
  let K := Icc (-δ) δ ×ˢ Icc l r
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hK.bddAbove_image (hF'.norm)
  have hi : Integrable (fun _ : ℝ => M) μ :=
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hFx : Integrable (fun s => F (0,s)) μ :=
    ((hF.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hDf := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u s => F (u,s)) (F' := fun u s => F' (u,s))
    (s := Ioo (-δ) δ) (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)
    (Eventually.of_forall (fun _ =>
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
    hFx h0.aestronglyMeasurable ?_ hi ?_).2
  · simp only [intervalIntegral.integral_of_le hlr]
    exact hDf
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := l) (b := r))] with s hs
    intro u hu
    exact hM ⟨(u,s),⟨⟨hu.1.le,hu.2.le⟩,⟨hs.1.le,hs.2⟩⟩,rfl⟩
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := l) (b := r))] with s hs
    exact fun u hu => hd u hu s ⟨hs.1.le,hs.2⟩

variable (D : SmoothCanonicalCut E X)

noncomputable def normalEnergyFunctional (N : SmoothLapse X) (u v : ℝ → E)
    (l r τ : ℝ) : ℝ :=
  ∫ s in l..r, normalJetDensity D.tension D.potential D.base N.field
    (D.z s+τ • u s) (actualTangent D s+τ • deriv u s) (D.pCan s+τ • v s)

theorem normalEnergyFunctional_actual_jet (N : SmoothLapse X) (u v : ℝ → E)
    (hu : ContDiff ℝ 1 u) (l r τ : ℝ) :
    normalEnergyFunctional D N u v l r τ =
      ∫ s in l..r, normalJetDensity D.tension D.potential D.base N.field
        (D.z s+τ • u s) (deriv (fun y => D.z y+τ • u y) s) (D.pCan s+τ • v s) := by
  apply intervalIntegral.integral_congr
  intro s _
  have hZ := (D.z_smooth.differentiable (by decide) s).hasDerivAt
  have hU := (hu.differentiable (by decide) s).hasDerivAt.const_smul τ
  have hd : HasDerivAt (fun y => D.z y + τ • u y) (actualTangent D s+τ • deriv u s) s :=
    hZ.add hU
  simp only [hd.deriv]

def RegularTestVariation (u v : ℝ → E) (l r δ : ℝ) : Prop :=
  ∀ τ ∈ Icc (-δ) δ, ∀ s ∈ Icc l r,
    0 < shellRad D.tension
      (mechanicalMomentum D.potential (D.z s+τ • u s) (actualTangent D s+τ • deriv u s)
        (D.pCan s+τ • v s))
      (actualTangent D s+τ • deriv u s)

/-- Any fixed smooth test variation stays on the physical square-root
branch for a uniformly small parameter on a compact cut. -/
theorem normal_regularTest_exists (u v : ℝ → E) (hu : ContDiff ℝ 1 u) (hv : Continuous v)
    (l r : ℝ) : ∃ δ > 0, RegularTestVariation D u v l r δ := by
  let z := fun p : ℝ × ℝ => D.z p.2+p.1 • u p.2
  let q := fun p : ℝ × ℝ => actualTangent D p.2+p.1 • deriv u p.2
  let pCan := fun p : ℝ × ℝ => D.pCan p.2+p.1 • v p.2
  let rad := fun y => shellRad D.tension (mechanicalMomentum D.potential (z y) (q y) (pCan y)) (q y)
  have hz : Continuous z := (D.z_smooth.continuous.comp continuous_snd).add
    (continuous_fst.smul (hu.continuous.comp continuous_snd))
  have hq : Continuous q := ((tangent_contDiff_one D).continuous.comp continuous_snd).add
    (continuous_fst.smul ((hu.continuous_deriv (by decide)).comp continuous_snd))
  have hp : Continuous pCan := (D.p_smooth.continuous.comp continuous_snd).add
    (continuous_fst.smul (hv.comp continuous_snd))
  have hb := D.B_smooth.continuous.comp hz
  have hP : Continuous (fun y => mechanicalMomentum D.potential (z y) (q y) (pCan y)) :=
    hp.sub (hb.clm_apply hq)
  have hRad : Continuous rad := (hP.inner hP).add (continuous_const.mul (hq.inner hq))
  have hK : ({0}:Set ℝ) ×ˢ Icc l r ⊆ rad ⁻¹' Ioi 0 := by
    rintro ⟨t,s⟩ ⟨(rfl:t=0),_⟩
    change 0 < rad (0,s)
    simpa [rad,z,q,pCan,actualTangent] using D.regular s
  obtain ⟨U,V,hU,_,h0,hI,hP'⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (isOpen_Ioi.preimage hRad) hK
  obtain ⟨ε,hε,hSu⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h0 (mem_singleton 0)))
  refine ⟨ε/2,by positivity,fun t ht s hs => ?_⟩
  have htU : t ∈ U := by
    apply hSu
    apply Metric.mem_ball.mpr
    rw [Real.dist_eq,sub_zero]
    exact (abs_le.mpr ht).trans_lt (by linarith)
  have hel : 0 < rad (t,s) := hP' ⟨htU,hI hs⟩
  exact hel

theorem normalEnergyFunctional_firstVariation (N : SmoothLapse X) (u v : ℝ → E)
    (hu : ContDiff ℝ 1 u) (hv : Continuous v) (l r δ : ℝ) (hlr : l ≤ r) (hδ : 0 < δ)
    (hreg : RegularTestVariation D u v l r δ) :
    HasDerivAt (normalEnergyFunctional D N u v l r)
      (∫ s in l..r, normalJetVariation D.tension D.potential D.base N.field
        (D.z s) (actualTangent D s) (D.pCan s) (u s) (deriv u s) (v s)) 0 := by
  let z := fun p : ℝ × ℝ => D.z p.2+p.1 • u p.2
  let q := fun p : ℝ × ℝ => actualTangent D p.2+p.1 • deriv u p.2
  let pCan := fun p : ℝ × ℝ => D.pCan p.2+p.1 • v p.2
  let F := fun y => normalJetDensity D.tension D.potential D.base N.field (z y) (q y) (pCan y)
  let F' := fun y => normalJetVariation D.tension D.potential D.base N.field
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
  have hF : Continuous F :=
    (N.smooth.continuous.comp (D.base.continuous.comp hz)).mul
      (((hP.inner hP).add (continuous_const.mul (hq.inner hq))).sqrt)
  have hF' : ContinuousOn F' (Icc (-δ) δ ×ˢ Icc l r) :=
    normalJetVariation_continuousOn D N hz.continuousOn hq.continuousOn hp.continuousOn
      (hu.continuous.comp continuous_snd).continuousOn (huz.comp continuous_snd).continuousOn
      (hv.comp continuous_snd).continuousOn (fun x hx => hreg x.1 hx.1 x.2 hx.2)
  have h0 : Continuous (fun s => F' (0,s)) := by
    apply continuousOn_univ.mp
    have h := normalJetVariation_continuousOn D N (S := Set.univ)
      D.z_smooth.continuous.continuousOn (tangent_contDiff_one D).continuous.continuousOn
      D.p_smooth.continuous.continuousOn hu.continuous.continuousOn
      huz.continuousOn hv.continuousOn (fun s _ => D.regular s)
    simpa only [F',z,q,pCan,zero_smul,add_zero] using h
  have H := integral_variation_real_at_zero F F' hF l r δ hlr hδ hF' h0 ?_
  · change HasDerivAt (normalEnergyFunctional D N u v l r) (∫ s in l..r, F' (0,s)) 0 at H
    simpa only [F',z,q,pCan,zero_smul,add_zero] using H
  · intro τ hτ s hs
    have hzτ : HasDerivAt (fun a : ℝ => D.z s+a • u s) (u s) τ := by
      simpa using ((hasDerivAt_id τ).smul_const (u s)).const_add (D.z s)
    have hqτ : HasDerivAt (fun a : ℝ => actualTangent D s+a • deriv u s) (deriv u s) τ := by
      simpa using ((hasDerivAt_id τ).smul_const (deriv u s)).const_add (actualTangent D s)
    have hpτ : HasDerivAt (fun a : ℝ => D.pCan s+a • v s) (v s) τ := by
      simpa using ((hasDerivAt_id τ).smul_const (v s)).const_add (D.pCan s)
    exact normalJetDensity_hasDerivAt D.tension D.potential D.base N.field D.B_skew
      (D.B_smooth.differentiable (by decide) _) (N.smooth.differentiable (by decide) _)
      hzτ hqτ hpτ (hreg τ ⟨hτ.1.le,hτ.2.le⟩ s hs)

/-- Exact inner-product integration by parts, exposing the endpoint
term instead of treating the boundary as periodic by definition. -/
theorem normal_inner_integral_by_parts (A B : ℝ → E) (hA : ContDiff ℝ 1 A)
    (hB : ContDiff ℝ 1 B) (l r : ℝ) :
    (∫ s in l..r, ⟪A s,deriv B s⟫) =
      ⟪A r,B r⟫-⟪A l,B l⟫ - ∫ s in l..r, ⟪deriv A s,B s⟫ := by
  have hi1 : IntervalIntegrable (fun s => ⟪A s,deriv B s⟫) volume l r :=
    (hA.continuous.inner (hB.continuous_deriv (by decide))).intervalIntegrable l r
  have hi2 : IntervalIntegrable (fun s => ⟪deriv A s,B s⟫) volume l r :=
    ((hA.continuous_deriv (by decide)).inner hB.continuous).intervalIntegrable l r
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => ((hA.differentiable (by decide) s).hasDerivAt.inner ℝ
      (hB.differentiable (by decide) s).hasDerivAt)) (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2] at h
  linarith

/-- Boundary complement to the canonical L² gradients. Compactly
supported lapses eliminate it, not a WZ choice at the corner. -/
theorem normalEnergyFunctional_weakGradient (N : SmoothLapse X) (u v : ℝ → E)
    (hu : ContDiff ℝ 1 u) (hv : Continuous v) (l r δ : ℝ) (hlr : l ≤ r) (hδ : 0 < δ)
    (hreg : RegularTestVariation D u v l r δ) :
    HasDerivAt (normalEnergyFunctional D N u v l r)
      ((∫ s in l..r, canonicalNormal_q D N s (u s) + ⟪normalF D N s,v s⟫) +
        (⟪normalK D N r,u r⟫-⟪normalK D N l,u l⟫)) 0 := by
  have h := normalEnergyFunctional_firstVariation D N u v hu hv l r δ hlr hδ hreg
  have hP : Continuous (fun s => lapsePositionGradient D.tension D.potential D.base
      N.field (D.z s) (actualTangent D s) (D.pCan s) (u s)) := by
    unfold lapsePositionGradient
    have hX := D.base.continuous.comp D.z_smooth.continuous
    have hU := D.base.continuous.comp hu.continuous
    have hNd :=
      ((N.smooth.continuous_fderiv (by decide)).comp hX).clm_apply hU
    have hBd := (((D.B_smooth.continuous_fderiv (by decide)).comp D.z_smooth.continuous).clm_apply
      hu.continuous).clm_apply (tangent_contDiff_one D).continuous
    have hF : Continuous (fun s => lapseMomentumGradient D.tension D.potential D.base
        N.field (D.z s) (actualTangent D s) (D.pCan s)) := by
      simp_rw [← normalF_is_jet D N]
      exact (smear_contDiff_one D N).continuous.smul (normalFzero_contDiff_one D).continuous
    exact ((energy_contDiff_one D).continuous.mul hNd).sub (hF.inner hBd)
  have hF : Continuous (normalF D N) :=
      (smear_contDiff_one D N).continuous.smul (normalFzero_contDiff_one D).continuous
  let A := fun s => lapsePositionGradient D.tension D.potential D.base N.field (D.z s)
    (actualTangent D s) (D.pCan s) (u s)
  let B := fun s => ⟪normalF D N s,v s⟫
  let C := fun s => ⟪normalK D N s,deriv u s⟫
  let K' := fun s => ⟪deriv (normalK D N) s,u s⟫
  have hiA : IntervalIntegrable A volume l r := hP.intervalIntegrable l r
  have hiB : IntervalIntegrable B volume l r := (hF.inner hv).intervalIntegrable l r
  have hiC : IntervalIntegrable C volume l r :=
    ((normalK_contDiff_one D N).continuous.inner (hu.continuous_deriv (by decide))).intervalIntegrable l r
  have hiK : IntervalIntegrable K' volume l r :=
    (((normalK_contDiff_one D N).continuous_deriv (by decide)).inner hu.continuous).intervalIntegrable l r
  have hiAB : IntervalIntegrable (fun s => A s+B s) volume l r := hiA.add hiB
  have hiAK : IntervalIntegrable (fun s => A s-K' s) volume l r := hiA.sub hiK
  simp only [normalJetVariation,← normalF_is_jet D N,← normalK_is_jet D N] at h
  change HasDerivAt _ (∫ s in l..r, A s+B s+C s) 0 at h
  change HasDerivAt _ ((∫ s in l..r, A s-K' s+B s)+_) 0
  rw [intervalIntegral.integral_add hiAK hiB,intervalIntegral.integral_sub hiA hiK]
  rw [intervalIntegral.integral_add hiAB hiC,intervalIntegral.integral_add hiA hiB,
    normal_inner_integral_by_parts _ _ (normalK_contDiff_one D N) hu] at h
  convert h using 1 <;> ring

theorem normalEnergyFunctional_canonical_gradient (N : SmoothLapse X) (u v : ℝ → E)
    (hu : ContDiff ℝ 1 u) (hv : Continuous v) (l r δ : ℝ) (hlr : l ≤ r) (hδ : 0 < δ)
    (hreg : RegularTestVariation D u v l r δ) (hL : smear D N l = 0) (hR : smear D N r = 0) :
    HasDerivAt (normalEnergyFunctional D N u v l r)
      (∫ s in l..r, canonicalNormal_q D N s (u s) + ⟪normalF D N s,v s⟫) 0 := by
  have h := normalEnergyFunctional_weakGradient D N u v hu hv l r δ hlr hδ hreg
  simpa only [normalK,hL,hR,zero_smul,inner_zero_left,sub_zero,add_zero] using h

end SAQG.Foundation.NormalCut
