import Release.RecordBandOptics
import Release.RecordBandEdge

/-! A genuinely finite nonzero band of the proposed cubic record profile
right above the first threshold. This identifies a model optical integral
against the actual N, before imposing any coherent crossed-channel data. -/
namespace SAQG.Release.FiniteRecordBand
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.HalfLineOptical SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Release.RecordBandOptics SAQG.Release.RecordBandEdge
open SAQG.Release.MixedInverse SAQG.Release.MeasuredAllTimelike
open SAQG.Release.PhysicalOpticalCertificate
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1250000

theorem cutoff_density_nonneg (p : ℝ → ℝ) (M lo : ℝ) (hn : ∀ s > lo, 0 < halfDensity p M lo s)
    (s : ℝ) : 0 ≤ halfDensity p M lo s := by
  by_cases hs : lo < s
  · exact (hn s hs).le
  · simp [halfDensity,hs]

/-- Exact §34 band weight of the model in terms of the same released N,
not a dN introduced after doing the angular integral. -/
theorem band_profile_eq_released_square (Q : PositiveShearMeasure) (p : ℝ → ℝ)
    (M lo : ℝ) (N : Measure ℝ) (B : Set ℝ) (hB : MeasurableSet B)
    (hp : Measurable p) (hn : ∀ s > lo, 0 < halfDensity p M lo s)
    (hN : N = volume.withDensity (fun s => ENNReal.ofReal (halfDensity p M lo s))) :
    (∫ s in B, weightedProfile Q p M lo s) =
      (∫ s in B, (tidalCoupling (physicalInertia Q M) s (fixedLip p M lo s))^2 ∂N)/
        (12*(physicalInertia Q M)^2) := by
  let n := halfDensity p M lo
  let g := fun s => tidalCoupling (physicalInertia Q M) s (fixedLip p M lo s)
  have hNm : Measurable n := halfDensity_measurable p hp M lo
  have hh : Measurable (fun s => ENNReal.ofReal (n s)) := ENNReal.measurable_ofReal.comp hNm
  have htop : ∀ᵐ s : ℝ ∂(volume.restrict B), ENNReal.ofReal (n s) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [hN,restrict_withDensity hB,integral_withDensity_eq_integral_toReal_smul hh htop]
  rw [← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun s => by
    change g s^2*n s/(12*(physicalInertia Q M)^2) =
      ((ENNReal.ofReal (n s)).toReal • (g s^2))/(12*(physicalInertia Q M)^2)
    rw [ENNReal.toReal_ofReal (cutoff_density_nonneg p M lo hn s),smul_eq_mul,mul_comm (n s)]

/-- A finite optical band is locally integrable and positive when the
pointwise actual density is positive, while coupling and density are
bounded there. No total elastic moment at infinity is required. -/
theorem bounded_positive_weighted_band (Q : PositiveShearMeasure) (p : ℝ → ℝ)
    (M lo l u C : ℝ) (hp : Measurable p) (hF : 0 < physicalInertia Q M)
    (hlu : l < u)
    (hband : ∀ s ∈ Ioo l u, |tidalCoupling (physicalInertia Q M) s (fixedLip p M lo s)| ≤ C ∧
      tidalCoupling (physicalInertia Q M) s (fixedLip p M lo s) ≠ 0 ∧
      0 < halfDensity p M lo s ∧ halfDensity p M lo s ≤ 1) :
    IntegrableOn (weightedProfile Q p M lo) (Ioo l u) ∧
      0 < ∫ s in Ioo l u, weightedProfile Q p M lo s := by
  let W := weightedProfile Q p M lo
  let F := physicalInertia Q M
  let g := fun s => tidalCoupling F s (fixedLip p M lo s)
  let n := halfDensity p M lo
  let den := 12*F^2
  have hDen : 0 < den := by unfold den F; positivity
  have hW (s : ℝ) (hs : s ∈ Ioo l u) : 0 < W s ∧ W s ≤ C^2/den := by
    obtain ⟨habs,hgn,hns,hns'⟩ := hband s hs
    change 0 < (g s)^2*n s/den ∧ (g s)^2*n s/den ≤ C^2/den
    refine ⟨div_pos (mul_pos (sq_pos_of_ne_zero hgn) hns) hDen,?_⟩
    apply (div_le_div_iff_of_pos_right hDen).mpr
    calc
      _ ≤ (g s)^2*1 := mul_le_mul_of_nonneg_left hns' (sq_nonneg _)
      _ = (g s)^2 := mul_one _
      _ = |g s|^2 := (sq_abs _).symm
      _ ≤ C^2 := pow_le_pow_left₀ (abs_nonneg _) habs _
  have hcI : IntegrableOn (fun _ : ℝ => C^2/den) (Ioo l u) := integrableOn_const (by simp)
  have hI : IntegrableOn W (Ioo l u) :=
    hcI.mono' (weightedProfile_measurable Q p hp M lo).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => by
        rw [Real.norm_eq_abs,abs_of_pos (hW s hs).1]
        exact (hW s hs).2)
  refine ⟨hI,(setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioo).mono (fun s hs => (hW s hs).1.le)) hI).2 ?_⟩
  have hE : Function.support W ∩ Ioo l u = Ioo l u :=
    inter_eq_right.mpr (fun s hs => (hW s hs).1.ne')
  rw [hE,Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlu)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The conditional cubic tidal coefficient is nonzero near the real
first edge and its positive optical square supplies a fixed finite
band. This is not yet an identification with a physical C₂ submeasure. -/
theorem actual_unit_nonzero_band (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x a b δ : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i)
    (hd : Function.Injective (baseGap S)) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    ∃ l u : ℝ, lo < l ∧ l < u ∧
      IntegrableOn (weightedProfile Q p 1 lo) (Ioo l u) ∧
      0 < ∫ s in Ioo l u, weightedProfile Q p 1 lo s := by
  intro Q p lo
  let F := physicalInertia Q 1
  let K := fixedLip p 1 lo
  let n := halfDensity p 1 lo
  let g (s : ℝ) := tidalCoupling F s (K s)
  have hF : 0 < F := (physical_mixed_pair_released S 1 x a b δ (by norm_num) hx ha hb hδ hg).1
  have hlo : 0 < lo := by
    unfold lo
    rw [lowest_eq S x hx]
    positivity [(loadedPort S x hx).positive (firstIndex S x hx)]
  obtain ⟨K0,hlt,hK⟩ := actual_fixed_edge_below_massless S B 1 x a b δ
    (by norm_num) hx ha hb hδ hg hv hd
  have hK0 : K0 < 0 := hlt.trans (mul_neg_of_neg_of_pos (neg_neg_of_pos hF) hlo)
  let H0 : ℝ := (-K0)/(F*lo)
  let U0 : ℝ := (H0-1)/lo
  have hH0 : 1 < H0 := by
    apply (lt_div_iff₀ (mul_pos hF hlo)).2
    linarith
  have hU0 : 0 < U0 := div_pos (sub_pos.mpr hH0) hlo
  have hEH : hLip F lo (K0:ℂ) = (H0:ℂ) := by
    unfold hLip H0
    push_cast
    rw [mul_neg,div_neg,neg_div]
  have hEU : uLip F lo (K0:ℂ) = (U0:ℂ) := by
    unfold uLip U0
    rw [hEH]
    push_cast
    rw [div_neg]
    ring
  have hS0 : Tendsto (fun h : ℝ => lo+h) (𝓝 (0:ℝ)) (𝓝 lo) := by
    simpa only [add_zero] using (show ContinuousAt (fun h : ℝ => lo+h) 0 by fun_prop).tendsto
  have hS := hS0.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ))
  have hSc := Complex.continuous_ofReal.continuousAt.tendsto.comp hS
  have hHc : Tendsto (fun h : ℝ => hLip F (lo+h) (K (lo+h))) (𝓝[>] (0:ℝ)) (𝓝 (H0:ℂ)) := by
    rw [← hEH]
    exact hK.div (hSc.neg.const_mul (F:ℂ))
      (mul_ne_zero (by exact_mod_cast hF.ne') (neg_ne_zero.mpr (by exact_mod_cast hlo.ne')))
  have hUc : Tendsto (fun h : ℝ => uLip F (lo+h) (K (lo+h))) (𝓝[>] (0:ℝ)) (𝓝 (U0:ℂ)) := by
    rw [← hEU]
    unfold uLip
    rw [hEH]
    exact ((tendsto_const_nhds (x:=(1:ℂ))).sub hHc).div hSc.neg
      (neg_ne_zero.mpr (by exact_mod_cast hlo.ne'))
  let g0 : ℝ := -3*F*H0^2*(3*U0^2)
  have hg0 : g0 < 0 := by
    unfold g0
    have hH' : 0 < H0 := by linarith
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hF) (sq_pos_of_pos hH'))
      (mul_pos (by norm_num) (sq_pos_of_pos hU0))
  have hG : Tendsto (fun h : ℝ => g (lo+h)) (𝓝[>] (0:ℝ)) (𝓝 g0) := by
    have hH := Complex.continuous_normSq.continuousAt.tendsto.comp hHc
    have hr := Complex.continuous_re.continuousAt.tendsto.comp hUc
    have hi := Complex.continuous_im.continuousAt.tendsto.comp hUc
    simpa only [g,tidalCoupling,g0,Function.comp_apply,Complex.normSq_ofReal,pow_two,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
      (hH.const_mul (-3*F)).mul (((hr.pow 2).const_mul 3).sub (hi.pow 2))
  have hZ : ContinuousAt opticalOfLip (K0:ℂ) := by
    unfold opticalOfLip
    apply (continuousAt_const.mul Complex.continuous_im.continuousAt).div
      (continuousAt_const.mul Complex.continuous_normSq.continuousAt)
    have hKn : (K0:ℂ) ≠ 0 := by exact_mod_cast hK0.ne
    exact (mul_pos (mul_pos (show (0:ℝ) < 2 by positivity) Real.pi_pos)
      (Complex.normSq_pos.mpr hKn)).ne' 
  have hN : Tendsto (fun h : ℝ => n (lo+h)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have H := hZ.tendsto.comp hK
    have h0 : opticalOfLip (K0:ℂ) = 0 := by
      unfold opticalOfLip
      rw [Complex.ofReal_im,mul_zero,zero_div]
    rw [h0] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with h hh
    exact (ite_eq_left (show lo<lo+h by linarith [show 0<h from hh])).symm
  have hJB : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), g (lo+h) ∈ Ioo (g0-1) 0 ∧ n (lo+h) < 1 :=
    (hG.eventually (Ioo_mem_nhds (by linarith) hg0)).and (hN.eventually (Iio_mem_nhds zero_lt_one))
  obtain ⟨e,he,hJ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hJB
  have hepos : 0 < e := he
  let l := lo+e/4
  let u := lo+e/2
  have hl : lo < l := by unfold l; linarith
  have hlu : l < u := by unfold l u; linarith
  have hpM : Measurable p := (actualClampedDensity_measurable S x a b).ennreal_toReal
  obtain ⟨hI,hB⟩ := bounded_positive_weighted_band Q p 1 lo l u (1-g0) hpM hF hlu (by
    intro s hs
    have hs0 : lo<s := hl.trans hs.1
    have he' : s-lo ∈ Ioo (0:ℝ) e := by
      constructor
      · exact sub_pos.mpr hs0
      · have h := hs.2
        unfold u at h
        linarith
    have h := hJ he'
    change g (lo+(s-lo)) ∈ Ioo (g0-1) 0 ∧ n (lo+(s-lo)) < 1 at h
    rw [show lo+(s-lo)=s by ring] at h
    exact ⟨by rw [abs_of_neg h.1.2]; linarith [h.1.1],h.1.2.ne,
      actual_halfDensity_pos S 1 x a b δ s (by norm_num) hx ha hb hδ hg hv hd hs0,h.2.le⟩)
  exact ⟨l,u,hl,hlu,hI,hB⟩

#print axioms band_profile_eq_released_square
#print axioms bounded_positive_weighted_band
#print axioms actual_unit_nonzero_band
end
end SAQG.Release.FiniteRecordBand
