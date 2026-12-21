import Dynamics.RingMeasuredPairTransport
import Dynamics.RingPairKernelAtoms

/-! The direct series in the measured image theorem is exactly the
original loaded two-propagator kernel, including M/(32π²) and the
physical factor z. -/
noncomputable section
open MeasureTheory Set ProbabilityTheory SAQG.Quantum SAQG.Causal
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ringResolvedDirectTest (δ θ l z : ℝ) (h n : ℤ) (q : ResolvedPair) : ℝ :=
  (2/l)*(Real.pi/2) *
    ((max δ (massSquaredMix q + parameterFraction q.2*z +
      (ringMomentum θ l n+q.2*probeMomentum l h)^2))^(3/2:ℝ))⁻¹

theorem ringResolvedDirectTest_measurable (δ θ l z : ℝ) (h n : ℤ) :
    Measurable (ringResolvedDirectTest δ θ l z h n) := by
  unfold ringResolvedDirectTest massSquaredMix mix parameterFraction
  fun_prop

theorem ringResolvedDirectTest_bound (δ θ l z : ℝ) (h n : ℤ)
    (hδ : 0 < δ) (hl : 0 < l) (q : ResolvedPair) :
    ‖ringResolvedDirectTest δ θ l z h n q‖ ≤ (2/l)*(Real.pi/2)*(δ^(3/2:ℝ))⁻¹ := by
  unfold ringResolvedDirectTest
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply inv_anti₀ (Real.rpow_pos_of_pos hδ _) _
  exact Real.rpow_le_rpow hδ.le (le_max_left _ _) (by norm_num)

theorem ring_loaded_resolved_test (S : SpectralPort ι) (B : ℝ) (c : LoadRange B)
    (θ l p δ : ℝ) (h n : ℤ) (hδ : 0 < δ) (hl : 0 < l)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    (∫ q, ringResolvedDirectTest δ θ l (p^2+probeMomentum l h^2) h n q
      ∂pairSamplingKernel S B c) =
      (2/l)*loadedRingResolvedMode S c.val θ l p c.property.1 h n := by
  let z := p^2+probeMomentum l h^2
  rw [show p^2+probeMomentum l h^2=z from rfl]
  rw [ring_pair_sampling_exact_integral S B c _ _ (ringResolvedDirectTest_measurable _ _ _ _ _ _)
    (ringResolvedDirectTest_bound _ _ _ _ _ _ hδ hl)]
  unfold loadedRingResolvedMode
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  let A := (loadedPort S c.val c.property.1).mass ij.1
  let B' := (loadedPort S c.val c.property.1).mass ij.2
  have hgA : δ ≤ A := loaded_gap S c.val δ c.property.1 hg ij.1
  have hgB : δ ≤ B' := loaded_gap S c.val δ c.property.1 hg ij.2
  have hz : 0 ≤ z := by unfold z; positivity
  have hh : (∫ u, ringResolvedDirectTest δ θ l z h n
      (ringPairParameterMap S B c ij.1 ij.2 u) ∂parameterMeasure) =
      (2/l)*(Real.pi/2) * (∫ u in (0:ℝ)..1,
        ((linePairDenominator (ringMomentum θ l n^2+A)
          (ringMomentum θ l (n+h)^2+B') p u)^(3/2:ℝ))⁻¹) := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_const_mul]
    change ∫ u, _ ∂parameterMeasure = ∫ u, _ ∂parameterMeasure
    apply integral_congr_ae
    filter_upwards [parameter_ae] with u hu
    have hm : δ ≤ mix u A B' := by
      unfold mix
      have h₀ := mul_nonneg (show 0 ≤ 1-u by linarith [hu.2]) (sub_nonneg.mpr hgA)
      have h₁ := mul_nonneg hu.1.le (sub_nonneg.mpr hgB)
      nlinarith
    have hf : 0 ≤ parameterFraction u*z := by
      unfold parameterFraction
      exact mul_nonneg (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)) hz
    have hbd : δ ≤ mix u A B'+parameterFraction u*z+(ringMomentum θ l n+u*probeMomentum l h)^2 := by
      linarith [sq_nonneg (ringMomentum θ l n+u*probeMomentum l h)]
    unfold ringResolvedDirectTest ringPairParameterMap massSquaredMix
    change (2/l)*(Real.pi/2) * ((max δ
      (mix u A B'+parameterFraction u*z+(ringMomentum θ l n+u*probeMomentum l h)^2))^(3/2:ℝ))⁻¹ = _
    rw [max_eq_right hbd,finiteRing_pairDenominator_completed]
    unfold z
    congr 3
    ring
  rw [hh]
  ring

theorem ring_loaded_direct_test_from_rectangle (S : SpectralPort ι)
    (x a b θ l p δ : ℝ) (h n : ℤ) (hx : 0 ≤ x)
    (hδ : 0 < δ) (hl : 0 < l) (hg : ∀ i, δ ≤ S.mass i^2) :
    (∫ q, ringResolvedDirectTest δ θ l (p^2+probeMomentum l h^2) h n q
      ∂ringPhysicalPairMeasure S x a b) =
      (2/l)*(∫ r, if hc : 0 ≤ x+r.1+r.2 then
        loadedRingResolvedMode S (x+r.1+r.2) θ l p hc h n else 0
        ∂exposureMeasure a b) := by
  let G := ringResolvedDirectTest δ θ l (p^2+probeMomentum l h^2) h n
  let μ := exposureMeasure a b
  let κ := ringPhysicalPairKernel S x a b
  have hμ : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  have hG : Integrable G (κ ∘ₘ μ) := by
    change Integrable G (ringPhysicalPairMeasure S x a b)
    exact (integrable_const _).mono' (ringResolvedDirectTest_measurable δ θ l _ h n).aestronglyMeasurable
      (Filter.Eventually.of_forall (ringResolvedDirectTest_bound _ _ _ _ _ _ hδ hl))
  change (∫ q, G q ∂(κ ∘ₘ μ)) = _
  have hh : (∫ q, G q ∂(κ ∘ₘ μ)) = ∫ r, ∫ q, G q ∂κ r ∂μ := by
    rw [Measure.comp_eq_comp_const_apply] at hG ⊢
    rw [Kernel.integral_comp hG,Kernel.const_apply]
  rw [hh,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [exposure_support_inner a b] with r hr
  have hc : 0 ≤ x+r.1+r.2 := by linarith [hr.1.1,hr.2.1]
  have hlim : x+r.1+r.2 ≤ max 0 (x+a+b) :=
    (show x+r.1+r.2 ≤ x+a+b by linarith [hr.1.2,hr.2.2]).trans (le_max_right _ _)
  rw [dif_pos hc]
  unfold κ ringPhysicalPairKernel
  rw [Kernel.comap_apply]
  have H := ring_loaded_resolved_test S (max 0 (x+a+b)) (clippedLoad x _ (le_max_left _ _) r)
    θ l p δ h n hδ hl hg
  simpa [G, clippedLoad,min_eq_right hlim,max_eq_right hc] using H

#print axioms ring_loaded_resolved_test
#print axioms ring_loaded_direct_test_from_rectangle
end SAQG.Full.Dynamics
