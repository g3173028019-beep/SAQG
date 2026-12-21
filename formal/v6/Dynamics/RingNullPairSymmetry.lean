import Dynamics.RingPairKernelAtoms
import Dynamics.RingWindingPhase
import Dynamics.RingMeasuredPairTransport

/-! The true ordered pairs of the same physical port are exchangeable.
At the null probe this converts the shifted theta image into the
printed cosine-of-winding times cosine-of-travelling-phase expression. -/
noncomputable section
open MeasureTheory Set ProbabilityTheory SAQG.Quantum intervalIntegral
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ring_conditional_physical_null_phase (S : SpectralPort ι)
    (L θ t δ : ℝ) (c : LoadRange L) (n : ℤ)
    (hδ : 0 < δ) (ht : 0 < t) (hg : ∀ i, δ ≤ S.mass i^2) :
    let N := (n:ℝ)*(2*Real.pi)
    let W := fun q : ResolvedPair => Real.exp (-t*max δ (massSquaredMix q))
    (∫ q, W q*Real.cos (θ+N*q.2) ∂pairSamplingKernel S L c) =
    ∫ q, W q*(Real.cos θ*Real.cos (N*q.2)) ∂pairSamplingKernel S L c := by
  intro N W
  let P := loadedPort S c.val c.property.1
  let w := fun ij : ι×ι => loadedPairWeight S c.val c.property.1 ij.1 ij.2
  let f := fun q : ResolvedPair => W q*Real.cos (θ+N*q.2)
  let g := fun q : ResolvedPair => W q*(Real.cos θ*Real.cos (N*q.2))
  have hfm : Measurable f := by unfold f W massSquaredMix mix; fun_prop
  have hgm : Measurable g := by unfold g W massSquaredMix mix; fun_prop
  have hW (q : ResolvedPair) : 0 ≤ W q ∧ W q ≤ 1 := by
    unfold W
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (hδ.le.trans (le_max_left _ _)))⟩
  have hfb (q : ResolvedPair) : ‖f q‖ ≤ 1 := by
    unfold f
    rw [norm_mul,Real.norm_of_nonneg (hW q).1,Real.norm_eq_abs (Real.cos _)]
    exact (mul_le_of_le_one_right (hW q).1 (Real.abs_cos_le_one _)).trans (hW q).2
  have hgb (q : ResolvedPair) : ‖g q‖ ≤ 1 := by
    unfold g
    rw [norm_mul,Real.norm_of_nonneg (hW q).1,norm_mul,
      Real.norm_eq_abs (Real.cos θ),Real.norm_eq_abs (Real.cos (N*q.2))]
    have hc : |Real.cos θ| * |Real.cos (N*q.2)| ≤ 1 :=
      mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
    exact (mul_le_of_le_one_right (hW q).1 hc).trans (hW q).2
  change (∫ q, f q ∂pairSamplingKernel S L c) = ∫ q, g q ∂pairSamplingKernel S L c
  rw [ring_pair_sampling_exact_integral S L c f 1 hfm hfb,
      ring_pair_sampling_exact_integral S L c g 1 hgm hgb]
  let F := fun ij : ι×ι => ∫ u, f (ringPairParameterMap S L c ij.1 ij.2 u) ∂parameterMeasure
  let G := fun ij : ι×ι => ∫ u, g (ringPairParameterMap S L c ij.1 ij.2 u) ∂parameterMeasure
  change (∑ ij, w ij*F ij) = ∑ ij,w ij*G ij
  have eqF (i j : ι) : F (i,j) = ∫ u in (0:ℝ)..1,
    windingPairWeight (P.mass i) (P.mass j) t 0 u * Real.cos (θ+N*u) := by
    unfold F
    rw [intervalIntegral.integral_of_le (by norm_num)]
    change ∫ u, _ ∂parameterMeasure = ∫ u, _ ∂parameterMeasure
    apply MeasureTheory.integral_congr_ae
    filter_upwards [parameter_ae] with u hu
    have hI := loaded_gap S c.val δ c.property.1 hg i
    have hJ := loaded_gap S c.val δ c.property.1 hg j
    have hm : δ ≤ mix u (P.mass i) (P.mass j) := by
      unfold mix
      have h₁ := mul_nonneg (show 0 ≤ 1-u by linarith [hu.2]) (sub_nonneg.mpr hI)
      have h₂ := mul_nonneg hu.1.le (sub_nonneg.mpr hJ)
      nlinarith
    unfold f W ringPairParameterMap massSquaredMix windingPairWeight mixedWindingMass
    simp only [mul_zero,add_zero]
    change Real.exp (-t*max δ (mix u (P.mass i) (P.mass j)))*Real.cos (θ+N*u) = _
    rw [max_eq_right hm]
    unfold mix
    congr 3
    ring
  have eqG (i j : ι) : G (i,j) = Real.cos θ *
    (∫ u in (0:ℝ)..1,
      windingPairWeight (P.mass i) (P.mass j) t 0 u * Real.cos (N*u)) := by
    unfold G
    rw [intervalIntegral.integral_of_le (by norm_num),← MeasureTheory.integral_const_mul]
    change ∫ u, _ ∂parameterMeasure = ∫ u, _ ∂parameterMeasure
    apply MeasureTheory.integral_congr_ae
    filter_upwards [parameter_ae] with u hu
    have hI := loaded_gap S c.val δ c.property.1 hg i
    have hJ := loaded_gap S c.val δ c.property.1 hg j
    have hm : δ ≤ mix u (P.mass i) (P.mass j) := by
      unfold mix
      have h₁ := mul_nonneg (show 0 ≤ 1-u by linarith [hu.2]) (sub_nonneg.mpr hI)
      have h₂ := mul_nonneg hu.1.le (sub_nonneg.mpr hJ)
      nlinarith
    unfold g W ringPairParameterMap massSquaredMix windingPairWeight mixedWindingMass
    simp only [mul_zero,add_zero]
    change Real.exp (-t*max δ (mix u (P.mass i) (P.mass j)))*(Real.cos θ*Real.cos (N*u)) = _
    rw [max_eq_right hm,show mix u (P.mass i) (P.mass j)=u*P.mass j+(1-u)*P.mass i by unfold mix; ring]
    ring
  have hpair (ij : ι×ι) : F ij+F ij.swap=2*G ij := by
    rcases ij with ⟨i,j⟩
    rw [show (i,j).swap=(j,i) from rfl,eqF,eqF,eqG]
    simpa only [N,mul_assoc] using winding_pair_twist_phase (P.mass i) (P.mass j) t 0 θ n
  have hw (i j : ι) : w (i,j)=w (j,i) := by unfold w loadedPairWeight; exact mul_comm _ _
  have hswap : (∑ ij : ι×ι, w ij * F ij.swap) = ∑ ij : ι×ι, w ij * F ij := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hw j i]
    rfl
  have H : (∑ ij, w ij*F ij)+(∑ ij, w ij*F ij.swap) = 2*(∑ ij,w ij*G ij) := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [← mul_add,hpair ij]
    ring
  rw [hswap] at H
  linarith

#print axioms ring_conditional_physical_null_phase
end SAQG.Full.Dynamics
