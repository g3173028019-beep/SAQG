import Release.MeasuredAllTimelike
import Dynamics.LowestLoadedChart

/-! The actual clamped all-energy density has a uniform positive floor
on each compact energy interval above its true first opening. -/
namespace SAQG.Release.MeasuredContinuumLowerBound
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedChart
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredAllTimelike
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1500000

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

/-- Exact positive pointwise lower bound for the physical first
projector over any finite positive load slice. -/
theorem lowest_projector_uniform (S : SpectralPort ι) (B : BaseFirstTwo S)
    (u v : ℝ) (hu : 0 < u) (huv : u ≤ v)
    (hw : ∀ j, 0 < S.w j) (hDist : Function.Injective (baseGap S)) :
    ∃ m > 0, ∀ c ∈ Icc u v, ∀ hc : 0 ≤ c,
      m ≤ (loadedPort S c hc).p (firstIndex S c hc) := by
  let g₁ := lowest S u-baseGap S B.first
  let g₂ := baseGap S B.second-lowest S v
  let g := min g₁ g₂
  have hv := hu.trans_le huv
  have hg₁ : 0 < g₁ := sub_pos.mpr (lowest_in_first_gap S B u hu hw hDist).1
  have hg₂ : 0 < g₂ := sub_pos.mpr (lowest_in_first_gap S B v hv hw hDist).2
  have hg : 0 < g := lt_min hg₁ hg₂
  let m := g^2/v^2
  have hm : 0 < m := div_pos (sq_pos_of_pos hg) (sq_pos_of_pos hv)
  refine ⟨m,hm,?_⟩
  intro c hcv hc
  have hc' : 0 < c := hu.trans_le hcv.1
  have hl := lowest_monotone S hu.le hcv.1
  have hr := lowest_monotone S hc hcv.2
  have hGap (i : ι) : g ≤ |baseGap S i-lowest S c| := by
    by_cases hi : i = B.first
    · subst i
      rw [abs_of_nonpos (sub_nonpos.mpr ((sub_pos.mp hg₁).le.trans hl))]
      have h₁ : g ≤ g₁ := min_le_left _ _
      unfold g₁ at h₁
      linarith
    · have h₂ : g ≤ g₂ := min_le_right _ _
      have hle : lowest S c ≤ baseGap S i :=
        hr.trans ((sub_pos.mp hg₂).le.trans (B.second_le i hi))
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      unfold g₂ at h₂
      linarith [B.second_le i hi]
  let d := secularSlope S (lowest S c)
  have hSec : d ≤ 1/g^2 := by
    unfold d secularSlope
    calc
      _ ≤ ∑ i, S.w i/g^2 := by
        apply Finset.sum_le_sum
        intro i _
        have hS := pow_le_pow_left₀ hg.le (hGap i) 2
        rw [sq_abs] at hS
        exact div_le_div_of_nonneg_left (S.w_nonneg i) (sq_pos_of_pos hg) hS
      _ = _ := by rw [← Finset.sum_div,S.w_unit]
  have he : (loadedPort S c hc).p (firstIndex S c hc) = (c^2*d)⁻¹ := by
    unfold d
    rw [loaded_weight_secular S c hc' hw hDist,lowest_eq S c hc]
  have hP := loaded_projector_positive S c hc' hw hDist (firstIndex S c hc)
  rw [he] at hP
  have hd : 0 ≤ d := by
    unfold d secularSlope
    exact Finset.sum_nonneg fun i _ => div_nonneg (S.w_nonneg i) (sq_nonneg _)
  have hD : c^2*d ≤ v^2/g^2 := by
    calc
      _ ≤ v^2*(1/g^2) := mul_le_mul (pow_le_pow_left₀ hc hcv.2 2) hSec hd (sq_nonneg _)
      _ = _ := by ring
  rw [he]
  calc
    m = (v^2/g^2)⁻¹ := by unfold m; rw [inv_div]
    _ ≤ _ := inv_anti₀ (inv_pos.mp hP) hD

private theorem equal_pair_density_floor (l s upper : ℝ)
    (hl : 0 < l) (hs : 4*l < s) (hup : s ≤ upper) :
    ENNReal.ofReal (2/upper^2) ≤ physicalPairDensity s ((l,l),0) := by
  let m := Real.sqrt l
  have hl' : m^2 = l := Real.sq_sqrt hl.le
  have hSum : (m+m)^2 = 4*l := by nlinarith
  have hP : 0 < s := (by positivity : 0 < 4*l).trans hs
  have hD : pairDiscriminant m m s = (s-4*l)*s := by
    unfold pairDiscriminant
    rw [hSum,sub_self,show (0:ℝ)^2=0 by norm_num,sub_zero]
  have hDPos : 0 < pairDiscriminant m m s := by rw [hD]; exact mul_pos (sub_pos.mpr hs) hP
  have hRt : Real.sqrt (pairDiscriminant m m s) ≤ s := by
    calc
      _ ≤ Real.sqrt (s^2) := Real.sqrt_le_sqrt (by rw [hD]; nlinarith [mul_nonneg hl.le hP.le])
      _ = _ := Real.sqrt_sq hP.le
  have hU : s*Real.sqrt (pairDiscriminant m m s) ≤ upper^2 := by
    rw [pow_two]
    exact mul_le_mul hup (hRt.trans hup) (Real.sqrt_nonneg _) (hP.le.trans hup)
  have hDen : 0 < s*Real.sqrt (pairDiscriminant m m s) :=
    mul_pos hP (Real.sqrt_pos.mpr hDPos)
  change ENNReal.ofReal (2/upper^2) ≤
    (if (m+m)^2<s then 2*oneBranchPairDensity m m 1 s else 0)
  rw [ite_eq_left (by rw [hSum]; exact hs)]
  unfold oneBranchPairDensity
  rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_one_div]
  exact div_le_div_of_nonneg_left (by norm_num) hDen hU

private theorem small_rectangle_mass (a b e : ℝ) (he : 0 < e) (hea : e ≤ a) (heb : e ≤ b) :
    exposureMeasure a b (Ioc (e/2) e ×ˢ Ioc (e/2) e) = ENNReal.ofReal ((e/2)^2) := by
  have h (v : ℝ) (hev : e ≤ v) : volume.restrict (Ioc (0:ℝ) v) (Ioc (e/2) e) =
      ENNReal.ofReal (e/2) := by
    have hSub : Ioc (e/2) e ⊆ Ioc (0:ℝ) v := Ioc_subset_Ioc (by positivity) hev
    rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr hSub,Real.volume_Ioc,
      show e-e/2=e/2 by ring]
  unfold exposureMeasure
  rw [Measure.prod_prod,h a hea,h b heb,← ENNReal.ofReal_mul (by positivity : 0 ≤ e/2),pow_two]

/-- The actual clamped pair spectrum has a strict **uniform** lower
bound on every compact energy interval past its true first opening.
There is no assumed density upper bound or PV regularity. -/
theorem actual_clamped_density_uniform_floor (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x a b lower upper : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ j, 0 < S.w j) (hDist : Function.Injective (baseGap S))
    (hl : 4*lowest S x < lower) (hlu : lower ≤ upper) :
    ∃ d > 0, ∀ s ∈ Icc lower upper,
      ENNReal.ofReal d ≤ actualClampedDensityENNReal S x a b s := by
  let e := min (min a b) ((lower-4*lowest S x)/16)
  let U := Ioc (e/2) e ×ˢ Ioc (e/2) e
  have he : 0 < e := lt_min (lt_min ha hb) (div_pos (sub_pos.mpr hl) (by norm_num))
  have hem : e ≤ min a b := min_le_left _ _
  have hea : e ≤ a := hem.trans (min_le_left _ _)
  have heb : e ≤ b := hem.trans (min_le_right _ _)
  have hecut : e ≤ (lower-4*lowest S x)/16 := min_le_right _ _
  have hLp : 0 < lowest S x := by rw [lowest_eq S x hx]; exact (loadedPort S x hx).positive _
  have hUp : 0 < upper := ((by positivity : 0 < 4*lowest S x).trans hl).trans_le hlu
  obtain ⟨m,hm,hM⟩ := lowest_projector_uniform S B (x+e) (x+2*e)
    (add_pos_of_nonneg_of_pos hx he) (by linarith) hw hDist
  let A := m^2*(2/upper^2)
  let D := A*(e/2)^2
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro s hs
  have hM₁ : Measurable (physicalPairDensity s) :=
    physicalPairDensity_measurable.comp (measurable_const.prodMk measurable_id)
  let F := fun q : ℝ×ℝ => ∫⁻ ξ, physicalPairDensity s ξ ∂sampler S x a b q
  have hUF (q : ℝ×ℝ) (hq : q ∈ U) : ENNReal.ofReal A ≤ F q := by
    have hu : q.1 ∈ Ioc (e/2) e := hq.1
    have hv : q.2 ∈ Ioc (e/2) e := hq.2
    have hE : 0 < e/2 := by positivity
    have ha₁ : q.1 ∈ Ioc (0:ℝ) a := ⟨hE.trans hu.1,hu.2.trans hea⟩
    have hb₁ : q.2 ∈ Ioc (0:ℝ) b := ⟨hE.trans hv.1,hv.2.trans heb⟩
    let c := x+q.1+q.2
    have hcG : c ∈ Icc (x+e) (x+2*e) := ⟨by unfold c; linarith [hu.1,hv.1],
      by unfold c; linarith [hu.2,hv.2]⟩
    have hxc : x ≤ c := by linarith [hcG.1]
    have hc : 0 ≤ c := hx.trans hxc
    have hL := (lowest_lip_domain S).dist_le_mul c hc x hx
    simp only [Real.dist_eq,NNReal.coe_one,one_mul,abs_of_nonneg (sub_nonneg.mpr hxc)] at hL
    have hLc : lowest S c ≤ lowest S x+(c-x) := by
      linarith [(le_abs_self (lowest S c-lowest S x)).trans hL]
    have h11 : 4*lowest S c < s := by linarith [hcG.2,hecut,hs.1]
    let k := firstIndex S c hc
    let P := loadedPort S c hc
    have hMass : P.mass k = lowest S c := (lowest_eq S c hc).symm
    have hLPos : 0 < lowest S c := hMass ▸ P.positive k
    have hMp : m ≤ P.p k := hM c hcG hc
    let W (ij : ι×ι) := ENNReal.ofReal (loadedPairWeight S c hc ij.1 ij.2)*
      physicalPairDensity s ((P.mass ij.1,P.mass ij.2),0)
    have hTerm : ENNReal.ofReal A ≤ W (k,k) := by
      unfold A W
      rw [ENNReal.ofReal_mul (sq_nonneg m),hMass]
      apply mul_le_mul'
      · apply ENNReal.ofReal_le_ofReal
        change m^2 ≤ P.p k*P.p k
        rw [← pow_two]
        exact pow_le_pow_left₀ hm.le hMp 2
      · exact equal_pair_density_floor (lowest S c) s upper hLPos h11 hs.2
    unfold F
    rw [exact_sample_eval S x a b q ha₁ hb₁ s hc]
    change ENNReal.ofReal A ≤ ∑ ij, W ij
    exact hTerm.trans (Finset.single_le_sum (fun ij _ => show 0 ≤ W ij from zero_le)
      (Finset.mem_univ (k,k)))
  have hU : MeasurableSet U := measurableSet_Ioc.prod measurableSet_Ioc
  have hBnd (q : ℝ×ℝ) : U.indicator (fun _ => ENNReal.ofReal A) q ≤ F q := by
    by_cases hq : q ∈ U
    · rw [indicator_of_mem hq]; exact hUF q hq
    · rw [indicator_of_notMem hq]; exact zero_le
  change ENNReal.ofReal D ≤
    ∫⁻ ξ, physicalPairDensity s ξ ∂(exposureMeasure a b).bind (sampler S x a b)
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hM₁.aemeasurable]
  change ENNReal.ofReal D ≤ ∫⁻ q, F q ∂exposureMeasure a b
  calc
    _ = ENNReal.ofReal A*exposureMeasure a b U := by
      unfold D U
      rw [small_rectangle_mass a b e he hea heb,ENNReal.ofReal_mul hA.le]
    _ = ∫⁻ q, U.indicator (fun _ => ENNReal.ofReal A) q ∂exposureMeasure a b := by
      rw [lintegral_indicator hU,lintegral_const,Measure.restrict_apply_univ]
    _ ≤ _ := lintegral_mono hBnd

#print axioms lowest_projector_uniform
#print axioms actual_clamped_density_uniform_floor

end
end SAQG.Release.MeasuredContinuumLowerBound
