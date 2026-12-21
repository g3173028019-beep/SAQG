import Foundation.AmbientRibbonStressMeasure
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Actual compact-worldsheet ambient metric differential at fixed map
and fixed compact current. The regularity window and domination are
derived from compactness and the original positive loaded root.
The resulting variation is the true normalized Dirac pushforward test. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

noncomputable def ambientMetricAffine (g H : StressSpacetime → StressCovariant) (s : ℝ)
    (x : StressSpacetime) : StressCovariant := g x+s • H x

theorem ambientStressPair_affine (g H : StressSpacetime → StressCovariant)
    (s : ℝ) (x u v : StressSpacetime) :
    ambientStressPair (ambientMetricAffine g H s x) u v =
      ambientStressPair (g x) u v+s*ambientStressPair (H x) u v := by
  simp only [ambientStressPair,ambientMetricAffine,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_four]
  ring

theorem ambientRibbonGamma_affine (κ : ℝ) (g H : StressSpacetime → StressCovariant)
    (X : NullEmbedChart → StressSpacetime) (U : SmoothSU3 NullEmbedChart)
    (s : ℝ) (p : NullEmbedChart) :
    ambientRibbonGamma κ (ambientMetricAffine g H s) X U p =
      auxPerturb (ambientRibbonGamma κ g X U p) (ambientStressPullback H X p) s := by
  simp only [ambientRibbonGamma,ambientStressPullback,loadedCompactGamma,auxPerturb,ambientStressPair_affine]
  congr 1 <;> ring

noncomputable def ambientRibbonShift (κ : ℝ) (g H : StressSpacetime → StressCovariant)
    (X : NullEmbedChart → StressSpacetime) (U : SmoothSU3 NullEmbedChart)
    (s : ℝ) (p : NullEmbedChart) : Sym2 ℝ :=
  auxPerturb (ambientRibbonGamma κ g X U p) (ambientStressPullback H X p) s

noncomputable def ambientRibbonDensityAt (T κ : ℝ) (g H : StressSpacetime → StressCovariant)
    (X : NullEmbedChart → StressSpacetime) (U : SmoothSU3 NullEmbedChart)
    (s : ℝ) (p : NullEmbedChart) : ℝ :=
  loadedCompactAreaDensity T κ (ambientStressPullback (ambientMetricAffine g H s) X p)
    (current U p nullU) (current U p nullV)

noncomputable def ambientRibbonDerivativeAt (T κ : ℝ) (g H : StressSpacetime → StressCovariant)
    (X : NullEmbedChart → StressSpacetime) (U : SmoothSU3 NullEmbedChart)
    (s : ℝ) (p : NullEmbedChart) : ℝ :=
  let Γ := ambientRibbonShift κ g H X U s p
  T/(2*Real.sqrt (-Γ.det))*auxiliaryCofactor Γ (ambientStressPullback H X p)

theorem auxPerturb_shift (g H : Sym2 ℝ) (s t : ℝ) :
    auxPerturb (auxPerturb g H s) H (t-s) = auxPerturb g H t := by
  unfold auxPerturb
  congr 1 <;> ring

theorem auxPerturb_area_hasDerivAt (T s : ℝ) (G J : Sym2 ℝ) (hD : (auxPerturb G J s).det < 0) :
    HasDerivAt (fun t => (-T)*Real.sqrt (-(auxPerturb G J t).det))
      (T/(2*Real.sqrt (-(auxPerturb G J s).det))*auxiliaryCofactor (auxPerturb G J s) J) s := by
  let D (t : ℝ) := -(auxPerturb G J t).det
  let A := auxiliaryCofactor (auxPerturb G J s) J
  have hA : HasDerivAt (fun t : ℝ => t-s) 1 s := (hasDerivAt_id s).sub_const s
  have hD0 := auxPerturb_neg_det_hasDerivAt_zero (auxPerturb G J s) J
  have hD1 := HasDerivAt.comp_of_eq (h := fun t : ℝ => t-s) (x := s) hD0 hA (by simp)
  have hD2 : HasDerivAt D (-A) s := by
    simpa only [Function.comp_def,D,A,auxPerturb_shift,mul_one] using hD1
  have hDn : D s ≠ 0 := neg_ne_zero.mpr hD.ne
  have hsqrt : HasDerivAt (fun t => Real.sqrt (D t))
      ((1/(2*Real.sqrt (D s)))*(-A)) s := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sqrt hDn).comp s hD2
  change HasDerivAt (fun t => (-T)*Real.sqrt (D t)) (T/(2*Real.sqrt (D s))*A) s
  have he : T/(2*Real.sqrt (D s))*A = (-T)*((1/(2*Real.sqrt (D s)))*(-A)) := by ring
  rw [he]
  exact HasDerivAt.const_mul (-T) hsqrt

theorem ambientRibbonDensityAt_hasDerivAt (T κ : ℝ) (g H : StressSpacetime → StressCovariant)
    (X : NullEmbedChart → StressSpacetime) (U : SmoothSU3 NullEmbedChart)
    (s : ℝ) (p : NullEmbedChart) (hD : (ambientRibbonShift κ g H X U s p).det < 0) :
    HasDerivAt (fun t => ambientRibbonDensityAt T κ g H X U t p)
      (ambientRibbonDerivativeAt T κ g H X U s p) s := by
  let G := ambientRibbonGamma κ g X U p
  let J := ambientStressPullback H X p
  have he : (fun t => ambientRibbonDensityAt T κ g H X U t p) =
      (fun t => (-T)*Real.sqrt (-(auxPerturb G J t).det)) := by
    funext t
    change (-T)*Real.sqrt (-(ambientRibbonGamma κ (ambientMetricAffine g H t) X U p).det) = _
    rw [ambientRibbonGamma_affine]
  rw [he]
  exact auxPerturb_area_hasDerivAt T s G J hD

theorem ambientRibbonShift_cont (κ : ℝ) (g H : StressSpacetime → StressCovariant)
    (hg : Continuous g) (hH : Continuous H) (X : NullEmbedChart → StressSpacetime)
    (hX : ContDiff ℝ 2 X) (U : SmoothSU3 NullEmbedChart) :
    Continuous (fun z : ℝ × NullEmbedChart => (ambientRibbonShift κ g H X U z.1 z.2).tt) ∧
    Continuous (fun z : ℝ × NullEmbedChart => (ambientRibbonShift κ g H X U z.1 z.2).ts) ∧
    Continuous (fun z : ℝ × NullEmbedChart => (ambientRibbonShift κ g H X U z.1 z.2).ss) := by
  obtain ⟨h0,h1,h2⟩ := ambientRibbonGamma_cont κ g hg X hX U
  obtain ⟨k0,k1,k2⟩ := ambientStressPullback_cont H hH X hX
  exact ⟨(h0.comp continuous_snd).add (continuous_fst.mul (k0.comp continuous_snd)),
    (h1.comp continuous_snd).add (continuous_fst.mul (k1.comp continuous_snd)),
    (h2.comp continuous_snd).add (continuous_fst.mul (k2.comp continuous_snd))⟩

theorem ambientRibbonShift_det_cont (κ : ℝ) (g H : StressSpacetime → StressCovariant)
    (hg : Continuous g) (hH : Continuous H) (X : NullEmbedChart → StressSpacetime)
    (hX : ContDiff ℝ 2 X) (U : SmoothSU3 NullEmbedChart) :
    Continuous (fun z : ℝ × NullEmbedChart => (ambientRibbonShift κ g H X U z.1 z.2).det) := by
  obtain ⟨h0,h1,h2⟩ := ambientRibbonShift_cont κ g H hg hH X hX U
  exact (h0.mul h2).sub (h1.mul h1)

theorem ambientRibbonDerivative_contOn (T κ : ℝ) (g H : StressSpacetime → StressCovariant)
    (hg : Continuous g) (hH : Continuous H) (X : NullEmbedChart → StressSpacetime)
    (hX : ContDiff ℝ 2 X) (U : SmoothSU3 NullEmbedChart)
    (K : Set (ℝ × NullEmbedChart))
    (hK : ∀ z ∈ K, (ambientRibbonShift κ g H X U z.1 z.2).det < 0) :
    ContinuousOn (fun z : ℝ × NullEmbedChart => ambientRibbonDerivativeAt T κ g H X U z.1 z.2) K := by
  obtain ⟨h0,h1,h2⟩ := ambientRibbonShift_cont κ g H hg hH X hX U
  obtain ⟨k0,k1,k2⟩ := ambientStressPullback_cont H hH X hX
  have hD := ambientRibbonShift_det_cont κ g H hg hH X hX U
  have hR : Continuous (fun z : ℝ × NullEmbedChart => Real.sqrt (-(ambientRibbonShift κ g H X U z.1 z.2).det)) :=
    Real.continuous_sqrt.comp hD.neg
  have hn : ∀ z ∈ K, (2:ℝ)*Real.sqrt (-(ambientRibbonShift κ g H X U z.1 z.2).det) ≠ 0 :=
    fun z hz => mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (neg_pos.mpr (hK z hz))).ne'
  have hC : Continuous (fun z : ℝ × NullEmbedChart =>
      auxiliaryCofactor (ambientRibbonShift κ g H X U z.1 z.2) (ambientStressPullback H X z.2)) := by
    exact ((h2.mul (k0.comp continuous_snd)).sub
      ((continuous_const.mul h1).mul (k1.comp continuous_snd))).add (h0.mul (k2.comp continuous_snd))
  exact (continuous_const.continuousOn.div (continuous_const.mul hR).continuousOn hn).mul hC.continuousOn

noncomputable def ambientRibbonActionAt (T κ : ℝ) (g H : StressSpacetime → StressCovariant)
    (X : NullEmbedChart → StressSpacetime) (U : SmoothSU3 NullEmbedChart)
    (S : Set NullEmbedChart) (s : ℝ) : ℝ :=
  ∫ p in S, ambientRibbonDensityAt T κ g H X U s p

theorem ambientRibbonActionAt_variation_is_stress_pushforward (T κ : ℝ)
    (g H : StressSpacetime → StressCovariant) (hg : Continuous g) (hH : Continuous H)
    (hSym : ∀ x i j, H x i j = H x j i)
    (X : NullEmbedChart → StressSpacetime) (hX : ContDiff ℝ 2 X) (U : SmoothSU3 NullEmbedChart)
    (S : Set NullEmbedChart) (hS : IsCompact S)
    (hD : ∀ p ∈ S, (ambientRibbonGamma κ g X U p).det < 0) :
    HasDerivAt (ambientRibbonActionAt T κ g H X U S)
      ((ambientRibbonStressTest T κ g X U S H)/2) 0 := by
  let μ : Measure NullEmbedChart := volume.restrict S
  let F := ambientRibbonDensityAt T κ g H X U
  let F' := ambientRibbonDerivativeAt T κ g H X U
  let D (z : ℝ × NullEmbedChart) := (ambientRibbonShift κ g H X U z.1 z.2).det
  have hSD := ambientRibbonShift_det_cont κ g H hg hH X hX U
  have hRegular : ∀ᶠ s : ℝ in 𝓝 (0:ℝ), ∀ p ∈ S, D (s,p) < 0 := by
    apply hS.eventually_forall_of_forall_eventually
    intro p hp
    apply (isOpen_lt hSD continuous_const).mem_nhds
    simpa [D,ambientRibbonShift,auxPerturb_zero] using hD p hp
  obtain ⟨δ,hδ,hδB⟩ := Metric.mem_nhds_iff.mp hRegular
  have hhalf : 0 < δ/2 := by positivity
  let K := Metric.closedBall (0:ℝ) (δ/2) ×ˢ S
  have hK : IsCompact K := (isCompact_closedBall (0:ℝ) (δ/2)).prod hS
  have hRegK (z : ℝ × NullEmbedChart) (hz : z ∈ K) : D z < 0 := by
    refine hδB ?_ z.2 hz.2
    exact Metric.closedBall_subset_ball (by linarith) hz.1
  have hderivC := ambientRibbonDerivative_contOn T κ g H hg hH X hX U K hRegK
  obtain ⟨M,hM⟩ := hK.bddAbove_image hderivC.norm
  have hFcont (t : ℝ) : Continuous (F t) := by
    have hm : Continuous (fun p => -(ambientRibbonShift κ g H X U t p).det) :=
      (hSD.comp (continuous_const.prodMk continuous_id)).neg
    have he : F t = fun p => (-T)*Real.sqrt (-(ambientRibbonShift κ g H X U t p).det) := by
      funext p
      change (-T)*Real.sqrt (-(ambientRibbonGamma κ (ambientMetricAffine g H t) X U p).det) = _
      rw [ambientRibbonGamma_affine]
      rfl
    rw [he]
    exact continuous_const.mul (Real.continuous_sqrt.comp hm)
  have hF'0 : ContinuousOn (F' 0) S := by
    apply hderivC.comp (continuous_const.prodMk continuous_id).continuousOn
    exact fun p hp => ⟨Metric.mem_closedBall_self hhalf.le,hp⟩
  have hMeas : ∀ᶠ t in 𝓝 (0:ℝ), AEStronglyMeasurable (F t) μ :=
    Eventually.of_forall fun t => (hFcont t).aestronglyMeasurable
  have hF0 : Integrable (F 0) μ := (hFcont 0).continuousOn.integrableOn_compact hS
  have hF'0m : AEStronglyMeasurable (F' 0) μ := (hF'0.integrableOn_compact hS).aestronglyMeasurable
  have hMInt : Integrable (fun _ : NullEmbedChart => M) μ :=
    continuous_const.continuousOn.integrableOn_compact hS
  have hLocal := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (s := Metric.ball 0 (δ/2)) (Metric.ball_mem_nhds _ hhalf)
    hMeas hF0 hF'0m ?_ hMInt ?_).2
  · change HasDerivAt (ambientRibbonActionAt T κ g H X U S) (∫ p in S,F' 0 p) 0 at hLocal
    have hEq : (∫ p in S,F' 0 p) = (ambientRibbonStressTest T κ g X U S H)/2 := by
      rw [ambientRibbonStressTest_dirac_pairing,div_eq_mul_inv,mul_comm,← integral_const_mul]
      apply setIntegral_congr_fun hS.isClosed.measurableSet
      intro p _
      change F' 0 p = (2:ℝ)⁻¹*(∑ i, ∑ j,
        ambientRibbonStressComponent T κ g X U i j p * H (X p) i j)
      rw [ambientRibbonStressComponent_contract T κ g X U H p (hSym (X p))]
      simp only [F',ambientRibbonDerivativeAt,ambientRibbonShift,auxPerturb_zero,div_eq_mul_inv]
      ring
    rw [hEq] at hLocal
    exact hLocal
  · filter_upwards [ae_restrict_mem (μ := volume) hS.isClosed.measurableSet] with p hp
    intro t ht
    exact hM ⟨(t,p),⟨Metric.ball_subset_closedBall ht,hp⟩,rfl⟩
  · filter_upwards [ae_restrict_mem (μ := volume) hS.isClosed.measurableSet] with p hp
    intro t ht
    exact ambientRibbonDensityAt_hasDerivAt T κ g H X U t p
      (hRegK (t,p) ⟨Metric.ball_subset_closedBall ht,hp⟩)

#print axioms ambientRibbonActionAt_variation_is_stress_pushforward

end SAQG.Foundation.WessZumino
