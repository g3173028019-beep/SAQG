import Release.MeasuredAllTimelike
import Dynamics.LowestLoadedChart

/-! All-energy positivity of the actual clamped continuum. A positive
small exposure rectangle always sees a genuine first equal-mass pair
below any probe energy above the actual opening. -/
namespace SAQG.Release.MeasuredContinuumPositive
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedChart
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredAllTimelike
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1300000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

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

private theorem equal_pair_density_positive (l s : ℝ) (hl : 0 < l) (hs : 4*l < s) :
    0 < physicalPairDensity s ((l,l),0) := by
  let m := Real.sqrt l
  have hSq : (m+m)^2 = 4*l := by
    have hh : m^2 = l := Real.sq_sqrt hl.le
    nlinarith
  have hP : 0 < s := (by positivity : 0 < 4*l).trans hs
  have hD : 0 < pairDiscriminant m m s := by
    unfold pairDiscriminant
    rw [hSq,sub_self,show (0:ℝ)^2=0 by norm_num,sub_zero]
    exact mul_pos (sub_pos.mpr hs) hP
  change 0 < (if (m+m)^2<s then 2*oneBranchPairDensity m m 1 s else 0)
  rw [ite_eq_left (by rw [hSq]; exact hs)]
  apply ENNReal.mul_pos (by norm_num)
  unfold oneBranchPairDensity
  exact (ENNReal.ofReal_pos.mpr (div_pos one_pos (mul_pos hP (Real.sqrt_pos.mpr hD)))).ne'

private theorem exposure_subrectangle_pos (a b e : ℝ) (he : 0 < e) (hea : e ≤ a) (heb : e ≤ b) :
    0 < exposureMeasure a b (Ioc (0:ℝ) e ×ˢ Ioc (0:ℝ) e) := by
  have h (v : ℝ) (hev : e ≤ v) : volume.restrict (Ioc (0:ℝ) v) (Ioc 0 e) = ENNReal.ofReal e := by
    rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc_right hev),
      Real.volume_Ioc,sub_zero]
  unfold exposureMeasure
  rw [Measure.prod_prod,h a hea,h b heb]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr he).ne' (ENNReal.ofReal_pos.mpr he).ne'

/-- The exact actual all-energy clamped density is strictly positive
at every probe energy above the physical lowest threshold. This is an
ENNReal statement, so it does not require pointwise finiteness. -/
theorem actual_clamped_density_pos_above (S : SpectralPort ι) (x a b s : ℝ)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ i, 0 < S.w i) (hDist : Function.Injective (baseGap S))
    (hs : 4*lowest S x < s) :
    0 < actualClampedDensityENNReal S x a b s := by
  let e := min (min a b) ((s-4*lowest S x)/16)
  let U := Ioc (0:ℝ) e ×ˢ Ioc (0:ℝ) e
  have he : 0 < e := lt_min (lt_min ha hb) (div_pos (sub_pos.mpr hs) (by norm_num))
  have hem : e ≤ min a b := min_le_left _ _
  have hea : e ≤ a := hem.trans (min_le_left _ _)
  have heb : e ≤ b := hem.trans (min_le_right _ _)
  have hecut : e ≤ (s-4*lowest S x)/16 := min_le_right _ _
  have hM : Measurable (physicalPairDensity s) :=
    physicalPairDensity_measurable.comp (measurable_const.prodMk measurable_id)
  let g := fun q : ℝ×ℝ => ∫⁻ ξ, physicalPairDensity s ξ ∂sampler S x a b q
  have hg : Measurable g := hM.lintegral_kernel
  have hUG : U ⊆ Function.support g := by
    intro q hq
    have hu : q.1 ∈ Ioc (0:ℝ) e := hq.1
    have hv₁ : q.2 ∈ Ioc (0:ℝ) e := hq.2
    have ha₁ : q.1 ∈ Ioc (0:ℝ) a := ⟨hu.1,hu.2.trans hea⟩
    have hb₁ : q.2 ∈ Ioc (0:ℝ) b := ⟨hv₁.1,hv₁.2.trans heb⟩
    let c := x+q.1+q.2
    have hc : 0 < c := by unfold c; linarith [hu.1,hv₁.1]
    have hxc : x ≤ c := by unfold c; linarith [hu.1,hv₁.1]
    have hL := (lowest_lip_domain S).dist_le_mul c hc.le x hx
    simp only [Real.dist_eq,NNReal.coe_one,one_mul,abs_of_nonneg (sub_nonneg.mpr hxc)] at hL
    have hLc : lowest S c ≤ lowest S x+(c-x) := by
      linarith [(le_abs_self (lowest S c-lowest S x)).trans hL]
    have h11 : 4*lowest S c < s := by
      unfold c at hLc
      linarith [hu.2,hv₁.2,hecut,hs]
    let k := firstIndex S c hc.le
    let P := loadedPort S c hc.le
    have hPos : 0 < P.p k := loaded_projector_positive S c hc hv hDist k
    have hMass : P.mass k = lowest S c := (lowest_eq S c hc.le).symm
    have hLPos : 0 < lowest S c := hMass ▸ P.positive k
    have hTerm : 0 < ENNReal.ofReal (loadedPairWeight S c hc.le k k) *
        physicalPairDensity s ((P.mass k,P.mass k),0) := by
      rw [hMass]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (mul_pos hPos hPos)).ne'
        (equal_pair_density_positive (lowest S c) s hLPos h11).ne'
    apply ne_of_gt
    change 0 < ∫⁻ ξ, physicalPairDensity s ξ ∂sampler S x a b q
    rw [exact_sample_eval S x a b q ha₁ hb₁ s hc.le]
    let W (ij : ι×ι) := ENNReal.ofReal (loadedPairWeight S c hc.le ij.1 ij.2)*
      physicalPairDensity s ((P.mass ij.1,P.mass ij.2),0)
    change 0 < ∑ ij, W ij
    change 0 < W (k,k) at hTerm
    exact hTerm.trans_le (Finset.single_le_sum (fun ij _ => show 0 ≤ W ij from zero_le)
      (Finset.mem_univ (k,k)))
  change 0 < ∫⁻ ξ, physicalPairDensity s ξ ∂(exposureMeasure a b).bind (sampler S x a b)
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hM.aemeasurable]
  exact (lintegral_pos_iff_support hg).mpr
    ((exposure_subrectangle_pos a b e he hea heb).trans_le (measure_mono hUG))

/-- No literal open clamped spectral gap remains above the actual
opening (this does not assert a pointwise real-boundary or released
density theorem outside the separately verified energy bands). -/
theorem actual_clamped_mass_open_above (S : SpectralPort ι) (x a b δ l r : ℝ)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2)
    (hv : ∀ i, 0 < S.w i) (hDist : Function.Injective (baseGap S))
    (hlr : l < r) (hr : 4*lowest S x < r) :
    0 < (mixedExposureShearMeasure S x a b δ hx hd hg).mu (Ioo l r) := by
  let p := actualClampedDensityENNReal S x a b
  let t := max l (4*lowest S x)
  have ht : t < r := max_lt hlr hr
  have hp : Measurable p := actualClampedDensity_measurable S x a b
  have hU : Ioo t r ⊆ Function.support p ∩ Ioo l r := by
    intro y hy
    have hlo : 4*lowest S x < y := (le_max_right _ _).trans_lt hy.1
    exact ⟨(actual_clamped_density_pos_above S x a b y hx ha hb hv hDist hlo).ne',
      (le_max_left _ _).trans_lt hy.1,hy.2⟩
  rw [actual_mixed_measure_density S x a b δ hx hd hg,withDensity_apply _ measurableSet_Ioo]
  apply (setLIntegral_pos_iff hp).mpr
  exact (show 0 < volume (Ioo t r) by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)).trans_le (measure_mono hU)

#print axioms actual_clamped_density_pos_above
#print axioms actual_clamped_mass_open_above

end
end SAQG.Release.MeasuredContinuumPositive
