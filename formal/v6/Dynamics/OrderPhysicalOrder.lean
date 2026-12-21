import Dynamics.OrderPhysicalSubordination
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-! Strict middle comparison integrated in the actual measured common
chart. Its tails are bounded by the true positive zero-frequency mass
plus the fixed contact, independent of the jump realizations. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped ENNReal
namespace SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance : SFinite ringTime := by unfold ringTime; infer_instance
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

private theorem lintegral_strict_ae {E : Type*} [MeasurableSpace E] (μ : Measure E) [NeZero μ]
    (f g : E → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hfi : ∫⁻ x, f x ∂μ ≠ ∞) (hfg : ∀ᵐ x ∂μ, f x < g x) :
    (∫⁻ x, f x ∂μ) < ∫⁻ x, g x ∂μ := by
  by_contra! hb
  have hN : (∫⁻ x, g x-f x ∂μ)=0 := by
    rw [lintegral_sub hf hfi (hfg.mono (fun _ h => h.le)),tsub_eq_zero_of_le hb]
  have he := (lintegral_eq_zero_iff (show Measurable (fun x => g x-f x) by fun_prop)).1 hN
  obtain ⟨x,hx,hz⟩ := (hfg.and he).exists
  exact (ne_of_gt (tsub_pos_of_lt hx)) hz

private theorem measuredTimeBounds (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (t u : ℝ) :
    ∀ᵐ q ∂((measuredTimeLaw S hr hs t).prod (measuredTimeLaw S hr hs u)), t ≤ q.1 ∧ u ≤ q.2 := by
  refine (Measure.ae_prod_iff_ae_ae
    ((measurableSet_Ici : MeasurableSet (Ici t)).prod measurableSet_Ici)).2 ?_
  filter_upwards [(measuredJumpRates S hr hs).timeLaw_lower t] with q hq
  exact ((measuredJumpRates S hr hs).timeLaw_lower u).mono
    (fun _ hp => ⟨hq,hp⟩)

private theorem dampingBounds (t u z : ℝ) (q : ℝ×ℝ) (ht : 0 < t) (hu : 0 < u) (hz : 0 ≤ z)
    (hqt : t ≤ q.1) (hqu : u ≤ q.2) :
    0 ≤ resolvedPairDamping z q ∧ resolvedPairDamping z q ≤ (t+u)⁻¹ ∧
      0 ≤ compliancePairDamping t u z q ∧ compliancePairDamping t u z q ≤ (t+u)⁻¹ := by
  have hT := add_pos ht hu
  have hQ := add_pos (ht.trans_le hqt) (hu.trans_le hqu)
  have hFirst : 0 ≤ harmonicProperTime q.1 q.2 :=
    (harmonicProperTime_pos _ _ (ht.trans_le hqt) (hu.trans_le hqu)).le
  have hSecond : 0 ≤ harmonicProperTime t u := (harmonicProperTime_pos _ _ ht hu).le
  unfold resolvedPairDamping compliancePairDamping
  refine ⟨div_nonneg (Real.exp_nonneg _) hQ.le,?_,div_nonneg (Real.exp_nonneg _) hQ.le,?_⟩
  · calc
      _ ≤ (q.1+q.2)⁻¹ := by
        rw [← one_div]
        exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.2
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hz) hFirst)) hQ.le
      _ ≤ _ := inv_anti₀ hT (add_le_add hqt hqu)
  · calc
      _ ≤ (q.1+q.2)⁻¹ := by
        rw [← one_div]
        exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.2
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hz) hSecond)) hQ.le
      _ ≤ _ := inv_anti₀ hT (add_le_add hqt hqu)

private theorem chartConditional_order (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (t u z : ℝ) (ht : 0 < t) (hu : 0 < u) (hz : 0 < z) :
    actualTwoLegExpectation S hr hs t u (fun q => ENNReal.ofReal (resolvedPairDamping z q)) <
    actualTwoLegExpectation S hr hs t u (fun q => ENNReal.ofReal (compliancePairDamping t u z q)) := by
  let μ := (measuredTimeLaw S hr hs t).prod (measuredTimeLaw S hr hs u)
  let f := resolvedPairDamping z
  let g := compliancePairDamping t u z
  have hf : Measurable f := by unfold f resolvedPairDamping harmonicProperTime; fun_prop
  have hg : Measurable g := by unfold g compliancePairDamping harmonicProperTime; fun_prop
  have hn : ∀ᵐ q ∂μ, 0 ≤ f q ∧ f q ≤ (t+u)⁻¹ ∧ 0 ≤ g q ∧ g q ≤ (t+u)⁻¹ := by
    filter_upwards [measuredTimeBounds S hr hs t u] with q hq
    exact dampingBounds t u z q ht hu hz.le hq.1 hq.2
  have hFI : Integrable f μ := by
    refine (integrable_const ((t+u)⁻¹)).mono' hf.aestronglyMeasurable ?_
    exact hn.mono (fun _ h => by rw [Real.norm_of_nonneg h.1]; exact h.2.1)
  have hGI : Integrable g μ := by
    refine (integrable_const ((t+u)⁻¹)).mono' hg.aestronglyMeasurable ?_
    exact hn.mono (fun _ h => by rw [Real.norm_of_nonneg h.2.2.1]; exact h.2.2.2)
  change (∫⁻ q, ENNReal.ofReal (f q) ∂μ) < ∫⁻ q, ENNReal.ofReal (g q) ∂μ
  rw [← ofReal_integral_eq_lintegral_ofReal hFI (hn.mono (fun _ h=>h.1)),
    ← ofReal_integral_eq_lintegral_ofReal hGI (hn.mono (fun _ h=>h.2.2.1))]
  have h := measuredProperTime_conditional_order S hr hs t u z ht hu hz
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (integral_nonneg_of_ae (hn.mono (fun _ h=>h.1)))).2 h

def measuredPairChartDensity (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c z : ℝ) (r : ℝ×ℝ) : ℝ≥0∞ :=
  measuredTimeWeight S c r.2 *
    actualTwoLegExpectation S hr hs (r.2*(1-r.1)) (r.2*r.1) (fun q => ENNReal.ofReal (resolvedPairDamping z q))

def measuredNuChartDensity (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c z : ℝ) (r : ℝ×ℝ) : ℝ≥0∞ :=
  measuredTimeWeight S c r.2 *
    actualTwoLegExpectation S hr hs (r.2*(1-r.1)) (r.2*r.1)
      (fun q => ENNReal.ofReal (compliancePairDamping (r.2*(1-r.1)) (r.2*r.1) z q))

theorem measuredPairChartDensity_measurable (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c z : ℝ) : Measurable (measuredPairChartDensity S hr hs c z) := by
  unfold measuredPairChartDensity
  let t := fun r : ℝ×ℝ => r.2*(1-r.1)
  let u := fun r : ℝ×ℝ => r.2*r.1
  have ht : Measurable t := by unfold t; fun_prop
  have hu : Measurable u := by unfold u; fun_prop
  have hW : Measurable (fun r : ℝ×ℝ => measuredTimeWeight S c r.2) := by
    unfold measuredTimeWeight properTimeTwoLeg
    fun_prop
  have hF : Measurable (fun r : (ℝ×ℝ)×(ℝ×ℝ) => ENNReal.ofReal (resolvedPairDamping z r.2)) := by
    unfold resolvedPairDamping harmonicProperTime
    fun_prop
  exact hW.mul (actualTwoLegExpectation_measurable S hr hs t u _ ht hu hF)

theorem measuredNuChartDensity_measurable (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c z : ℝ) : Measurable (measuredNuChartDensity S hr hs c z) := by
  unfold measuredNuChartDensity
  let t := fun r : ℝ×ℝ => r.2*(1-r.1)
  let u := fun r : ℝ×ℝ => r.2*r.1
  have ht : Measurable t := by unfold t; fun_prop
  have hu : Measurable u := by unfold u; fun_prop
  have hW : Measurable (fun r : ℝ×ℝ => measuredTimeWeight S c r.2) := by
    unfold measuredTimeWeight properTimeTwoLeg
    fun_prop
  have hF : Measurable (fun r : (ℝ×ℝ)×(ℝ×ℝ) => ENNReal.ofReal (compliancePairDamping (t r.1) (u r.1) z r.2)) := by
    unfold compliancePairDamping harmonicProperTime
    fun_prop
  exact hW.mul (actualTwoLegExpectation_measurable S hr hs t u _ ht hu hF)

theorem measuredPairChartDensity_bound (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c z u T : ℝ) (hz : 0 ≤ z) (hu : u ∈ Ioo (0:ℝ) 1) (hT : 0 < T) :
    measuredPairChartDensity S hr hs c z (u,T) ≤
      ENNReal.ofReal (Real.exp (-T*(reciprocalMeasuredPort S 0+c))) := by
  let t := T*(1-u)
  let v := T*u
  have ht : 0 < t := mul_pos hT (sub_pos.2 hu.2)
  have hv : 0 < v := mul_pos hT hu.1
  have hTv : t+v=T := by unfold t v; ring
  have hI : actualTwoLegExpectation S hr hs t v (fun q => ENNReal.ofReal (resolvedPairDamping z q)) ≤
      ENNReal.ofReal (T⁻¹) := by
    unfold actualTwoLegExpectation
    calc
      _ ≤ ∫⁻ _q, ENNReal.ofReal (T⁻¹) ∂((measuredTimeLaw S hr hs t).prod (measuredTimeLaw S hr hs v)) := by
        apply lintegral_mono_ae
        filter_upwards [measuredTimeBounds S hr hs t v] with q hq
        have hD := (dampingBounds t v z q ht hv hz hq.1 hq.2).2.1
        rw [hTv] at hD
        exact ENNReal.ofReal_le_ofReal hD
      _ = _ := by simp
  unfold measuredPairChartDensity
  apply le_trans (mul_le_mul_right hI (measuredTimeWeight S c T))
  unfold measuredTimeWeight properTimeTwoLeg
  rw [← ENNReal.ofReal_mul (mul_nonneg hT.le (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm T, mul_assoc, mul_inv_cancel₀ hT.ne',mul_one]

theorem measuredPairNu_chart_order (S : SpectralPort ι) (hr : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c z : ℝ) (hc : 0 ≤ c) (hz : 0 < z) :
    measuredPairChart S hr hs c z < measuredNuChart S hr hs c z := by
  let ν := parameterMeasure.prod ringTime
  let f := measuredPairChartDensity S hr hs c z
  let g := measuredNuChartDensity S hr hs c z
  have hf := measuredPairChartDensity_measurable S hr hs c z
  have hg := measuredNuChartDensity_measurable S hr hs c z
  change Measurable f at hf
  change Measurable g at hg
  have hN : ν ≠ 0 := by
    intro h
    have H : ν univ = ∞ := by
      unfold ν ringTime
      rw [Measure.prod_apply MeasurableSet.univ]
      simp [Measure.restrict_apply_univ,Real.volume_Ioi]
    have hz : (0 : Measure (ℝ×ℝ)) univ = 0 := by simp
    rw [h,hz] at H
    exact ENNReal.zero_ne_top H
  letI : NeZero ν := ⟨hN⟩
  have hSet : MeasurableSet ((Ioo (0:ℝ) 1).prod (Ioi (0:ℝ))) :=
    measurableSet_Ioo.prod measurableSet_Ioi
  have hAE : ∀ᵐ r ∂ν, r.1 ∈ Ioo (0:ℝ) 1 ∧ r.2 ∈ Ioi (0:ℝ) :=
    (Measure.ae_prod_iff_ae_ae hSet).2
      (parameter_ae.mono (fun _ hu => ringTime_ae.mono (fun _ hT => ⟨hu,hT⟩)))
  have hLt : ∀ᵐ r ∂ν, f r < g r := by
    filter_upwards [hAE] with r hr'
    have hT : 0 < r.2 := hr'.2
    have hu := hr'.1
    have H := chartConditional_order S hr hs _ _ z
      (mul_pos hT (sub_pos.2 hu.2)) (mul_pos hT hu.1) hz
    have hW : 0 < measuredTimeWeight S c r.2 := ENNReal.ofReal_pos.2 (mul_pos hT (Real.exp_pos _))
    have hWt : measuredTimeWeight S c r.2 ≠ ∞ := ENNReal.ofReal_ne_top
    exact ENNReal.mul_lt_mul_right hW.ne' hWt H
  let A := reciprocalMeasuredPort S 0+c
  have hA : 0 < A := add_pos_of_pos_of_nonneg (reciprocalMeasuredPort_pos S 0 le_rfl) hc
  have hF : (∫⁻ r, f r ∂ν) ≠ ∞ := by
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ r, ENNReal.ofReal (Real.exp (-r.2*A)) ∂ν := by
        apply lintegral_mono_ae
        exact hAE.mono (fun r hr' => measuredPairChartDensity_bound S hr hs c z r.1 r.2 hz.le hr'.1 hr'.2)
      _ < ∞ := by
        have hE : Measurable (fun T : ℝ => ENNReal.ofReal (Real.exp (-T*A))) := by fun_prop
        have hProd : (∫⁻ r, ENNReal.ofReal (Real.exp (-r.2*A)) ∂ν) =
            ∫⁻ _u, ∫⁻ t, ENNReal.ofReal (Real.exp (-t*A)) ∂ringTime ∂parameterMeasure :=
          lintegral_prod (fun r : ℝ×ℝ => ENNReal.ofReal (Real.exp (-r.2*A)))
            (hE.comp measurable_snd).aemeasurable
        rw [hProd,lintegral_const,measure_univ,mul_one]
        have hI : Integrable (fun T : ℝ => Real.exp (-T*A)) ringTime := by
          have hI0 : Integrable (fun T : ℝ => Real.exp (-A*T)) ringTime :=
            integrableOn_exp_mul_Ioi (a:= -A) (neg_lt_zero.2 hA) 0
          convert hI0 using 1
          funext T
          congr 1
          ring
        rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun _ => Real.exp_nonneg _))]
        exact ENNReal.ofReal_lt_top
  have h := lintegral_strict_ae ν f g hf hg hF hLt
  rw [lintegral_prod _ hf.aemeasurable,lintegral_prod _ hg.aemeasurable] at h
  exact h

private theorem resolvedPair_integrable (S : SpectralPort ι) (c p : ℝ) (hc : 0 ≤ c) :
    Integrable (fun k : ℝ×ℝ => compressedPort S.dynamics c (magSq k)*
      compressedPort S.dynamics c (magSq (k.1+p,k.2))) := by
  let F := fun (ij : ι×ι) (k : ℝ×ℝ) => loadedPairWeight S c hc ij.1 ij.2 *
    barePair (loadedPairMass S c hc ij.1) (loadedPairMass S c hc ij.2) p k
  have hI (ij : ι×ι) : Integrable (F ij) :=
    (plane_pair_integrable _ _ _ (loadedPairMass_pos S c hc ij.1)
      (loadedPairMass_pos S c hc ij.2)).const_mul _
  have he (k : ℝ×ℝ) :
      compressedPort S.dynamics c (magSq k)*compressedPort S.dynamics c (magSq (k.1+p,k.2)) =
        ∑ ij : ι×ι, F ij k := by
    rw [loaded_spectral_port S c _ hc (by unfold magSq; positivity),
      loaded_spectral_port S c _ hc (by unfold magSq; positivity),
      Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold F barePair loadedPairWeight
    rw [loadedPairMass_sq,loadedPairMass_sq]
    ring
  simpa only [he] using integrable_finsetSum Finset.univ (fun ij _ => hI ij)

theorem measuredPairResponse_eq_chart (S : SpectralPort ι) (hR : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c δ p : ℝ) (hc : 0 ≤ c) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    ENNReal.ofReal ((loadedFixedMeasure S c δ hc hd hg).response (p^2)) =
      measuredPairChart S hR hs c (p^2) := by
  have h := measuredPair_plane_lintegral_eq_chart S hR hs c p hc
  have hN : ∀ᵐ k : ℝ×ℝ ∂volume, 0 ≤ compressedPort S.dynamics c (magSq k) *
      compressedPort S.dynamics c (magSq (k.1+p,k.2)) := by
    filter_upwards with k
    rw [compressedPort_inv S.dynamics c _ hc (by unfold magSq; positivity),
      compressedPort_inv S.dynamics c _ hc (by unfold magSq; positivity)]
    exact mul_nonneg
      (inv_nonneg.2 (add_nonneg (reciprocalMeasuredPort_pos S _ (by unfold magSq; positivity)).le hc))
      (inv_nonneg.2 (add_nonneg (reciprocalMeasuredPort_pos S _ (by unfold magSq; positivity)).le hc))
  rw [← ofReal_integral_eq_lintegral_ofReal (resolvedPair_integrable S c p hc) hN,
    loadedFixed_euclidean_shear S c δ p hc hd hg,ENNReal.ofReal_mul Real.pi_pos.le] at h
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 Real.pi_pos).ne' ENNReal.ofReal_ne_top).1 h

/-- The literal middle inequality of ord:three, at every positive
physical transverse transfer with the same actual loaded support. -/
theorem actualPairResponse_lt_nu (S : SpectralPort ι) (hR : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (c δ z : ℝ) (hc : 0 ≤ c) (hd : 0 < δ) (hz : 0 < z)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    ENNReal.ofReal ((loadedFixedMeasure S c δ hc hd hg).response z) < measuredRadialNu S c z := by
  rw [← Real.sq_sqrt hz.le,measuredPairResponse_eq_chart S hR hs c δ (Real.sqrt z) hc hd hg,
    Real.sq_sqrt hz.le,measuredRadialNu_eq_chart S hR hs c z hc hz.le]
  exact measuredPairNu_chart_order S hR hs c z hc hz

#print axioms actualPairResponse_lt_nu
#print axioms measuredPairNu_chart_order
end SAQG.Full.Dynamics
