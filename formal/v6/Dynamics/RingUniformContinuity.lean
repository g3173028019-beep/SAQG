import Dynamics.RingFiniteProbe

/-! Actual h = 0 temporal continuity, with a summable physical
zero-probe envelope before the outer exposure dominated limit. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum SAQG.Causal
open scoped Topology
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem feynman_temporal_continuous (A B δ : ℝ)
    (hd : 0 < δ) (hA : δ ≤ A) (hB : δ ≤ B) :
    Continuous (fun p : ℝ => ∫ u in (0:ℝ)..1,
      ((linePairDenominator A B p u)^(3/2:ℝ))⁻¹) := by
  let D := fun p u : ℝ => max δ (linePairDenominator A B p u)
  have hC : Continuous (Function.uncurry D) := by
    unfold D Function.uncurry linePairDenominator mix parameterFraction
    fun_prop
  have hC' : Continuous (fun q : ℝ×ℝ => ((D q.1 q.2)^(3/2:ℝ))⁻¹) := by
    have hPow : Continuous (fun q : ℝ×ℝ => (D q.1 q.2)^(3/2:ℝ)) :=
      hC.rpow_const (fun _ => Or.inr (by norm_num))
    apply hPow.inv₀
    intro q
    exact (Real.rpow_pos_of_pos (hd.trans_le (le_max_left _ _)) _).ne'
  have H : Continuous (fun p : ℝ => ∫ u in (0:ℝ)..1, ((D p u)^(3/2:ℝ))⁻¹) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hC' 0 1
  convert H using 1
  funext p
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  have hL : δ ≤ linePairDenominator A B p u := by
    have ha := mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hA)
    have hb := mul_nonneg hu.1 (sub_nonneg.2 hB)
    have hc := mul_nonneg (mul_nonneg hu.1 (sub_nonneg.2 hu.2)) (sq_nonneg p)
    unfold linePairDenominator parameterFraction mix
    linarith
  unfold D
  dsimp only
  rw [max_eq_right hL]

theorem loadedRingProbeMode_continuous_p (S : SpectralPort ι)
    (c θ l δ : ℝ) (h n : ℤ) (hc : 0 ≤ c) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    Continuous (fun p : ℝ => loadedRingProbeMode S c θ l p h n) := by
  simp_rw [loadedRingProbe_mode_exact S c θ l _ hc h n]
  unfold loadedRingResolvedMode
  refine continuous_finsetSum _ (fun ij _ => continuous_const.mul (continuous_const.mul ?_))
  apply feynman_temporal_continuous (δ:=δ) _ _ hd
  · exact (loaded_gap S c δ hc hg ij.1).trans (le_add_of_nonneg_left (sq_nonneg _))
  · exact (loaded_gap S c δ hc hg ij.2).trans (le_add_of_nonneg_left (sq_nonneg _))

theorem loadedUniformProbeMode_nonneg (S : SpectralPort ι)
    (c θ l p δ : ℝ) (n : ℤ) (hc : 0 ≤ c) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    0 ≤ loadedRingProbeMode S c θ l p 0 n := by
  unfold loadedRingProbeMode
  apply integral_nonneg
  intro w
  unfold loadedRingProbeBody
  exact mul_nonneg (compressedPort_bound S.dynamics c _ δ hc (by positivity) hd (S.dynamics_gap δ hg)).1.le
    (compressedPort_bound S.dynamics c _ δ hc (by positivity) hd (S.dynamics_gap δ hg)).1.le

/-- The shifted frequency's square has exactly the same Lebesgue
integral; AM–GM then bounds the full h=0 probe by its true p=0 mode. -/
theorem loadedUniformProbeMode_bound (S : SpectralPort ι)
    (c θ l p δ : ℝ) (n : ℤ) (hc : 0 ≤ c) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    ‖loadedRingProbeMode S c θ l p 0 n‖ ≤ loadedRingProbeMode S c θ l 0 0 n := by
  let g := loadedRingProbeBody S c θ l 0 0 n
  have hgI : Integrable g := loadedRingProbeBody_integrable S c θ l 0 δ 0 n hc hd hg
  have hpI := loadedRingProbeBody_integrable S c θ l p δ 0 n hc hd hg
  have hgShift := hgI.comp_add_right p
  have he (w : ℝ) : loadedRingProbeBody S c θ l p 0 n w ≤ (1/2)*(g w+g (w+p)) := by
    unfold g loadedRingProbeBody
    simp only [add_zero]
    let a := compressedPort S.dynamics c (w^2+ringMomentum θ l n^2)
    let b := compressedPort S.dynamics c ((w+p)^2+ringMomentum θ l n^2)
    change a*b ≤ (1/2)*(a*a+b*b)
    nlinarith [sq_nonneg (a-b)]
  rw [Real.norm_of_nonneg (loadedUniformProbeMode_nonneg S c θ l p δ n hc hd hg)]
  unfold loadedRingProbeMode
  have H := integral_mono hpI ((hgI.add hgShift).const_mul (1/2:ℝ)) he
  rw [integral_const_mul,integral_add' hgI hgShift,integral_add_right_eq_self g p] at H
  simpa only [g,← two_mul,← mul_assoc,show (1/2:ℝ)*2=1 by norm_num,one_mul] using H

theorem loadedUniformProbeBubble_continuous_p (S : SpectralPort ι)
    (c θ l δ : ℝ) (hc : 0 ≤ c) (hl : 0 < l) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    Continuous (fun p : ℝ => loadedRingProbeBubble S c θ l p 0) := by
  unfold loadedRingProbeBubble
  apply Continuous.const_mul
  exact continuous_tsum (fun n => loadedRingProbeMode_continuous_p S c θ l δ 0 n hc hd hg)
    (loadedRingProbe_mode_summable S c θ l 0 δ 0 hc hl hd hg)
    (fun n p => loadedUniformProbeMode_bound S c θ l p δ n hc hd hg)

def loadedTemporalReadout (S : SpectralPort ι) (x a b θ l p : ℝ) : ℝ :=
  ∫ q, loadedRingProbeBubble S (x+q.1+q.2) θ l p 0 ∂exposureMeasure a b

/-- DCT for the actual outer load rectangle, including frequency
continuity of the full, already absolutely convergent mode series. -/
theorem loadedTemporalReadout_continuous (S : SpectralPort ι)
    (x a b θ l δ : ℝ) (hx : 0 ≤ x) (hl : 0 < l) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    Continuous (loadedTemporalReadout S x a b θ l) := by
  let μ := exposureMeasure a b
  letI : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  apply continuous_iff_continuousAt.2
  intro p
  change Tendsto (fun p' => ∫ q, loadedRingProbeBubble S (x+q.1+q.2) θ l p' 0 ∂μ)
    (𝓝 p) (𝓝 (∫ q, loadedRingProbeBubble S (x+q.1+q.2) θ l p 0 ∂μ))
  let C := (2/l)*(∑' n : ℤ, ∫ w, lineResolventSquare (δ+ringMomentum θ l n^2) w)
  refine tendsto_integral_filter_of_norm_le_const ?_ ⟨C,?_⟩ ?_
  · exact Eventually.of_forall (fun p' => ((loadedRingProbeBubble_measurable S θ l p' 0).comp
      (show Measurable (fun q : ℝ×ℝ => x+q.1+q.2) by fun_prop)).aestronglyMeasurable)
  · exact Eventually.of_forall (fun p' => by
      filter_upwards [exposure_support_inner a b] with q hq
      exact loadedRingProbeBubble_bound S (x+q.1+q.2) θ l p' δ 0 (by linarith [hq.1.1,hq.2.1]) hl hd hg)
  · filter_upwards [exposure_support_inner a b] with q hq
    exact (loadedUniformProbeBubble_continuous_p S (x+q.1+q.2) θ l δ
      (by linarith [hq.1.1,hq.2.1]) hl hd hg).continuousAt

theorem loadedUniformProbeMode_measurable_c (S : SpectralPort ι) (θ l : ℝ) (n : ℤ) :
    Measurable (fun c => loadedRingProbeMode S c θ l 0 0 n) := by
  let F : ℝ×ℝ → ℝ := fun q => compressedPort S.dynamics q.1 q.2
  let H : ℝ×ℝ → ℝ×ℝ := fun q => (q.1,q.2^2+ringMomentum θ l n^2)
  have hF : Measurable F := measurable_compressed S.dynamics
  have hH : Measurable H := by unfold H; fun_prop
  have h : StronglyMeasurable (fun q : ℝ×ℝ => loadedRingProbeBody S q.1 θ l 0 0 n q.2) := by
    apply Measurable.stronglyMeasurable
    simpa only [F,H,Function.comp_def,Pi.mul_def,loadedRingProbeBody,add_zero] using
      ((hF.comp hH).mul (hF.comp hH))
  exact h.integral_prod_right'.measurable

#print axioms loadedTemporalReadout_continuous
end SAQG.Full.Dynamics
