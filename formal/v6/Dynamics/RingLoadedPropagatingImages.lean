import Dynamics.RingLoadedDirectIdentification

/-! The original loaded finite Euclidean probe has the uncut
propagating image series on its actual rectangle, with exactly
the published prefactor and the actual integer transfer. -/
noncomputable section
open MeasureTheory Set SAQG.Quantum SAQG.Causal
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem mode_body_measurable (S : SpectralPort ι) (θ l p : ℝ) (h n : ℤ) :
    Measurable (fun c : ℝ×ℝ => loadedRingProbeBody S c.1 θ l p h n c.2) := by
  let F : ℝ×ℝ → ℝ := fun q => compressedPort S.dynamics q.1 q.2
  let g1 : ℝ×ℝ → ℝ×ℝ := fun q => (q.1,q.2^2+ringMomentum θ l n^2)
  let g2 : ℝ×ℝ → ℝ×ℝ := fun q => (q.1,(q.2+p)^2+ringMomentum θ l (n+h)^2)
  have hF : Measurable F := measurable_compressed S.dynamics
  have h1 : Measurable g1 := by unfold g1; fun_prop
  have h2 : Measurable g2 := by unfold g2; fun_prop
  simpa only [F,g1,g2,Function.comp_def,Pi.mul_def,loadedRingProbeBody] using
    (hF.comp h1).mul (hF.comp h2)

private theorem probe_mode_nonneg (S : SpectralPort ι) (c θ l p : ℝ) (h n : ℤ)
    (hc : 0 ≤ c) (δ : ℝ) (hδ : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    0 ≤ loadedRingProbeMode S c θ l p h n := by
  unfold loadedRingProbeMode
  apply integral_nonneg
  intro w
  unfold loadedRingProbeBody
  exact mul_nonneg
    (compressedPort_bound S.dynamics c _ δ hc (by positivity) hδ (S.dynamics_gap δ hg)).1.le
    (compressedPort_bound S.dynamics c _ δ hc (by positivity) hδ (S.dynamics_gap δ hg)).1.le

theorem ring_original_loaded_propagating_images (S : SpectralPort ι)
    (M x a b θ l p δ : ℝ) (h : ℤ) (hx : 0 ≤ x)
    (hδ : 0 < δ) (hl : 0 < l) (hg : ∀ i, δ ≤ S.mass i^2) :
    let z := p^2+probeMomentum l h^2
    let μ := ringPhysicalPairMeasure S x a b
    loadedRingProbeKernel S M x a b θ l p h = (M/(32*Real.pi^2))*z *
      ∑' w : ℤ, ∫ q, ∫ t,
        ringPairImageTime (massSquaredMix q + parameterFraction q.2*z) θ l q.2 h w t
          ∂ringTime ∂μ := by
  intro z μ
  let A := fun (n : ℤ) (q : ℝ×ℝ) =>
    (2/l)*loadedRingProbeMode S (x+q.1+q.2) θ l p h n
  let ν := exposureMeasure a b
  have hν : IsFiniteMeasure ν := by unfold ν exposureMeasure; infer_instance
  have hAM (n : ℤ) : AEStronglyMeasurable (A n) ν := by
    have M₀ : Measurable (fun c => loadedRingProbeMode S c θ l p h n) :=
      (mode_body_measurable S θ l p h n).stronglyMeasurable.integral_prod_right'.measurable
    exact ((M₀.comp (show Measurable (fun q : ℝ×ℝ => x+q.1+q.2) by fun_prop)).const_mul _).aestronglyMeasurable
  have hA0 : ∀ᵐ q ∂ν, ∀ n, 0 ≤ A n q := by
    filter_upwards [exposure_support_inner a b] with r hr
    intro n
    unfold A
    exact mul_nonneg (by positivity) (probe_mode_nonneg S _ θ l p h n
      (by linarith [hr.1.1,hr.2.1]) δ hδ hg)
  have hB : ∃ C : ℝ, ∀ c ≥ 0, ‖loadedRingProbeBubble S c θ l p h‖ ≤ C :=
    ⟨_,fun c hc => loadedRingProbeBubble_bound S c θ l p δ h hc hl hδ hg⟩
  obtain ⟨C,hC⟩ := hB
  have hAS : ∀ᵐ q ∂ν, Summable (fun n => A n q) ∧ (∑' n, A n q) ≤ C := by
    filter_upwards [exposure_support_inner a b] with r hr
    have hc : 0 ≤ x+r.1+r.2 := by linarith [hr.1.1,hr.2.1]
    refine ⟨(loadedRingProbe_mode_summable S _ θ l p δ h hc hl hδ hg).mul_left _,?_⟩
    unfold A
    rw [tsum_mul_left]
    exact (le_abs_self _).trans (hC _ hc)
  have he (n : ℤ) : (∫ q, A n q ∂ν) =
      ∫ r, ringResolvedDirectTest δ θ l z h n r ∂μ := by
    unfold μ z
    rw [ring_loaded_direct_test_from_rectangle S x a b θ l p δ h n hx hδ hl hg]
    unfold A ν
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [exposure_support_inner a b] with r hr
    have hc : 0 ≤ x+r.1+r.2 := by linarith [hr.1.1,hr.2.1]
    rw [dite_eq_left hc,loadedRingProbe_mode_exact S _ θ l p hc h]
  have hU := ring_physical_pair_heat_images S x a b θ l z δ h hδ hl
    (show 0 ≤ z by unfold z; positivity) hg
  have hD (n : ℤ) : (∫ r, ringResolvedDirectTest δ θ l z h n r ∂μ) =
    ∫ r, (2/l)*(Real.pi/2)*(((massSquaredMix r+parameterFraction r.2*z)+
      (ringMomentum θ l n+r.2*probeMomentum l h)^2)^(3/2:ℝ))⁻¹ ∂μ := by
    apply integral_congr_ae
    filter_upwards [ring_physical_pair_mass_gap S x a b δ hg,ring_physical_pair_fraction S x a b]
      with r hr hu
    have hs : 0 ≤ parameterFraction r.2*z := by
      unfold parameterFraction
      exact mul_nonneg (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)) (by unfold z; positivity)
    unfold ringResolvedDirectTest
    rw [max_eq_right (by linarith [sq_nonneg (ringMomentum θ l n+r.2*probeMomentum l h)])]
  unfold loadedRingProbeKernel
  change (M/(32*Real.pi^2))*z*(∫ q, loadedRingProbeBubble S (x+q.1+q.2) θ l p h ∂ν) = _
  congr 1
  have hE : (∫ q, loadedRingProbeBubble S (x+q.1+q.2) θ l p h ∂ν) =
      ∫ q, (∑' n, A n q) ∂ν := by
    simp_rw [A,tsum_mul_left,loadedRingProbeBubble]
  rw [hE,← ring_positive_exchange ν A (fun _ => C) (integrable_const C) hAM hA0 hAS]
  simp_rw [he,hD]
  exact hU

#print axioms ring_original_loaded_propagating_images
end SAQG.Full.Dynamics
