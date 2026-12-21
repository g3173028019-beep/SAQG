import Release.MeasuredAllTimelike
import Release.FirstBandExposure
import Dynamics.LowestLoadedRayleigh

/-! Select the actual single 11 pair in the literal first band from the
full measured spectrum, before doing the contact-coordinate substitution. -/
namespace SAQG.Release.FirstBandIsolation
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredAllTimelike
open SAQG.Release.FirstBandExposure
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem lowest_measurable (S : SpectralPort ι) : Measurable (lowest S) := by
  have h := (lowest_lip_domain S).continuousOn.comp_continuous
    (show Continuous (fun c : ℝ => max c 0) by fun_prop)
    (fun c => le_max_right c 0)
  have he : (lowest S ∘ fun c : ℝ => max c 0) = lowest S := by
    funext c
    let f (r : Ici (0:ℝ)) : ℝ := (loadedPort S r r.2).mass (firstIndex S r r.2)
    have h₁ : max (max c 0) 0 ∈ Ici (0:ℝ) := le_max_right (max c 0) 0
    have h₂ : max c 0 ∈ Ici (0:ℝ) := le_max_right c 0
    change f ⟨max (max c 0) 0,h₁⟩ = f ⟨max c 0,h₂⟩
    exact congrArg f (Subtype.ext (max_eq_left (le_max_right c 0)))
  rw [he] at h
  exact h.measurable

def equalBranchLoad (lam q : ℝ → ℝ) (x s t : ℝ) : ℝ≥0∞ :=
  if 0<t ∧ 4*lam (x+t)<s then
    (2:ℝ≥0∞)*oneBranchPairDensity (Real.sqrt (lam (x+t))) (Real.sqrt (lam (x+t)))
      ((q (x+t))^2) s
  else 0

private theorem equalBranchLoad_measurable (lam q : ℝ → ℝ) (hL : Measurable lam)
    (hQ : Measurable q) (x s : ℝ) : Measurable (equalBranchLoad lam q x s) := by
  unfold equalBranchLoad oneBranchPairDensity pairDiscriminant
  apply Measurable.ite
  · have hLm : Measurable (fun t : ℝ => 4*lam (x+t)) := by fun_prop
    change MeasurableSet (Ioi (0:ℝ) ∩ {t : ℝ | 4*lam (x+t)<s})
    exact measurableSet_Ioi.inter
      (measurableSet_lt hLm (measurable_const (a := s)))
  · fun_prop
  · exact measurable_const

private def sampler (S : SpectralPort ι) (x a b : ℝ) : Kernel (ℝ×ℝ) ResolvedPair :=
  (pairSamplingKernel S (max 0 (x+a+b))).comap
    (clippedLoad x (max 0 (x+a+b)) (le_max_left _ _))
    (clippedLoad_measurable x (max 0 (x+a+b)) (le_max_left _ _))

private instance sampler_markov (S : SpectralPort ι) (x a b : ℝ) :
    IsMarkovKernel (sampler S x a b) := by unfold sampler; infer_instance

omit [Nonempty ι] in
private theorem exact_sample_eval (S : SpectralPort ι) (x a b : ℝ) (q : ℝ×ℝ)
    (hu : q.1 ∈ Ioc 0 a) (hv : q.2 ∈ Ioc 0 b) (s : ℝ)
    (hc : 0 ≤ x+q.1+q.2) :
    (∫⁻ ξ, physicalPairDensity s ξ ∂sampler S x a b q) =
      ∑ ij : ι×ι, ENNReal.ofReal (loadedPairWeight S (x+q.1+q.2) hc ij.1 ij.2) *
        physicalPairDensity s (((loadedPort S (x+q.1+q.2) hc).mass ij.1,
          (loadedPort S (x+q.1+q.2) hc).mass ij.2),0) := by
  let B := max 0 (x+a+b)
  let c := x+q.1+q.2
  have hl : c ≤ B :=
    (show c ≤ x+a+b by unfold c; linarith [hu.2,hv.2]).trans (le_max_right _ _)
  have hq : clippedLoad x B (le_max_left _ _) q = (⟨c,hc,hl⟩ : LoadRange B) := by
    apply Subtype.ext
    exact (congrArg (max 0) (min_eq_right hl)).trans (max_eq_right hc)
  unfold sampler
  rw [Kernel.comap_apply]
  change (∫⁻ ξ, physicalPairDensity s ξ ∂pairSamplingKernel S B
    (clippedLoad x B (le_max_left _ _) q)) = _
  have hMeas : Measurable (physicalPairDensity s) :=
    physicalPairDensity_measurable.comp (measurable_const.prodMk measurable_id)
  rw [hq,lintegral_samplingKernel S B _ (physicalPairDensity s) hMeas]
  apply Finset.sum_congr rfl
  intro ij _
  congr 1
  have heq (t : ℝ) : physicalPairDensity s (((loadedPort S c hc).mass ij.1,
      (loadedPort S c hc).mass ij.2),t) =
      physicalPairDensity s (((loadedPort S c hc).mass ij.1,
        (loadedPort S c hc).mass ij.2),0) := rfl
  simp_rw [heq,lintegral_const,parameter_probability.measure_univ,mul_one]
  rfl

private theorem oneBranch_scale (m n w s : ℝ) (hw : 0 ≤ w) :
    ENNReal.ofReal w*(2*oneBranchPairDensity m n 1 s) = 2*oneBranchPairDensity m n w s := by
  unfold oneBranchPairDensity
  rw [mul_left_comm,← ENNReal.ofReal_mul hw]
  congr 2
  ring

/-- Actual all-energy clamped sample restricted to the lowest diagonal,
then expressed over the physical triangular load distribution. -/
theorem physical_first_band_triangle (S : SpectralPort ι) (x a b s : ℝ) (hx : 0 ≤ x)
    (ha : 0 < a) (hb : 0 < b) (q : ℝ → ℝ) (hq : Measurable q)
    (hqEq : ∀ c : ℝ, ∀ hc : 0 ≤ c, q c = (loadedPort S c hc).p (firstIndex S c hc))
    (j₂ : ι) (h₂ : ∀ i, i ≠ firstIndex S x hx →
      (loadedPort S x hx).mass j₂ ≤ (loadedPort S x hx).mass i)
    (hs : s < min (4*lowest S (x+min a b))
      ((Real.sqrt (lowest S x)+Real.sqrt ((loadedPort S x hx).mass j₂))^2)) :
    actualClampedDensityENNReal S x a b s =
      ∫⁻ t in Ioc (0:ℝ) (min a b), ENNReal.ofReal t *
        equalBranchLoad (lowest S) q x s t := by
  let L := lowest S
  let leftCut : ℝ := 4*L (x+min a b)
  let rightCut : ℝ := (Real.sqrt (L x)+Real.sqrt ((loadedPort S x hx).mass j₂))^2
  have hMin : s < min leftCut rightCut := hs
  have hU₁ : s < leftCut := hMin.trans_le (min_le_left leftCut rightCut)
  have hU₂ : s < rightCut := hMin.trans_le (min_le_right leftCut rightCut)
  let g := equalBranchLoad L q x s
  have hG : Measurable g := equalBranchLoad_measurable L q (lowest_measurable S) hq x s
  have hzero (t : ℝ) (ht : t ∉ Ioc (0:ℝ) (min a b)) : g t = 0 := by
    unfold g equalBranchLoad
    apply ite_eq_right
    intro h
    have ht' : min a b < t := by
      by_contra! hh
      exact ht ⟨h.1,hh⟩
    have hh := lowest_monotone S (show 0 ≤ x+min a b by positivity)
      (add_le_add le_rfl ht'.le)
    have hs' : s ≤ 4*L (x+t) := hU₁.le.trans
      (mul_le_mul_of_nonneg_left hh (by norm_num))
    exact (not_lt_of_ge hs') h.2
  rw [← exposure_sum_first_cut a b (min a b) (min_le_left _ _) (min_le_right _ _) g hG hzero]
  unfold actualClampedDensityENNReal
  change (∫⁻ ξ, physicalPairDensity s ξ ∂(exposureMeasure a b).bind (sampler S x a b)) = _
  have hMeas : Measurable (physicalPairDensity s) :=
    physicalPairDensity_measurable.comp (measurable_const.prodMk measurable_id)
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hMeas.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [exposure_support_inner a b] with p hp
  let c := x+p.1+p.2
  have hxc : x ≤ c := by unfold c; linarith [hp.1.1,hp.2.1]
  let hc : 0 ≤ c := hx.trans hxc
  let k := firstIndex S c hc
  let port := loadedPort S c hc
  have hk : port.mass k = L c := (lowest_eq S c hc).symm
  have hmin (i : ι) : L x ≤ port.mass i :=
    (lowest_monotone S hx hxc).trans ((lowest_eq S c hc).le.trans (firstIndex_min S c hc i))
  have hOther (i : ι) (hi : i ≠ k) : (loadedPort S x hx).mass j₂ ≤ port.mass i :=
    loaded_nonfirst_ge_base_second S hx hxc j₂ h₂ i hi
  have hThreshold (ij : ι×ι) (hij : ij ≠ (k,k)) :
     s ≤ (Real.sqrt (port.mass ij.1)+Real.sqrt (port.mass ij.2))^2 := by
    have hsum :
       Real.sqrt (L x)+Real.sqrt ((loadedPort S x hx).mass j₂) ≤
         Real.sqrt (port.mass ij.1)+Real.sqrt (port.mass ij.2) := by
      by_cases hi : ij.1 = k
      · have hj : ij.2 ≠ k := by
          intro hj
          exact hij (Prod.ext hi hj)
        exact add_le_add (Real.sqrt_le_sqrt (hmin _)) (Real.sqrt_le_sqrt (hOther _ hj))
      · rw [add_comm (Real.sqrt (L x))]
        exact add_le_add (Real.sqrt_le_sqrt (hOther ij.1 hi)) (Real.sqrt_le_sqrt (hmin ij.2))
    exact hU₂.le.trans
      (pow_le_pow_left₀ (by positivity) hsum 2)
  rw [exact_sample_eval S x a b p hp.1 hp.2 s hc]
  rw [Finset.sum_eq_single (k,k)]
  · have hW : loadedPairWeight S c hc k k = (q c)^2 := by
      unfold loadedPairWeight
      rw [hqEq c hc,pow_two]
    change ENNReal.ofReal (loadedPairWeight S c hc k k)*
      physicalPairDensity s ((port.mass k,port.mass k),0) = g (p.1+p.2)
    rw [hW,hk]
    unfold g equalBranchLoad physicalPairDensity
    have ht : 0 < p.1+p.2 := add_pos hp.1.1 hp.2.1
    have hc' : x+(p.1+p.2)=c := by unfold c; ring
    rw [hc']
    have hl : 0 < L c := hk ▸ port.positive k
    have hsq : (Real.sqrt (L c)+Real.sqrt (L c))^2 = 4*L c := by
      nlinarith [Real.sq_sqrt hl.le]
    have hh : (Real.sqrt (L c)+Real.sqrt (L c))^2 < s ↔ 4*L c < s := by rw [hsq]
    by_cases hs' : 4*L c < s
    · rw [ite_eq_left (hh.mpr hs'),ite_eq_left ⟨ht,hs'⟩,oneBranch_scale _ _ _ _ (sq_nonneg _)]
    · rw [ite_eq_right (fun h => hs' (hh.mp h)),ite_eq_right (fun h => hs' h.2),mul_zero]
  · intro ij _ hij
    change ENNReal.ofReal (loadedPairWeight S c hc ij.1 ij.2)*
      physicalPairDensity s ((port.mass ij.1,port.mass ij.2),0) = 0
    unfold physicalPairDensity
    rw [ite_eq_right (not_lt_of_ge (hThreshold ij hij)),mul_zero]
  · simp

#print axioms physical_first_band_triangle

end
end SAQG.Release.FirstBandIsolation
