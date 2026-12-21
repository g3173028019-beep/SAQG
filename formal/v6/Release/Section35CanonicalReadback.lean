import Release.Section35CanonicalL2
import Release.Reconstruction

/-! In the source's instantaneous canonical coordinates, the original
complex overlap is recovered with the factor 1/q under the half-line
integral. Both quadratures and arbitrary L² phases are retained. -/
namespace SAQG.Release.Canonical
open Filter Function MeasureTheory Set
open SAQG.Release.Reconstruction
open scoped Topology Interval InnerProductSpace NNReal
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 600

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

private theorem overlap_integrable_aux (v g : ℝ→G)
    (hv : AEStronglyMeasurable v volume) (hg : AEStronglyMeasurable g volume)
    (hvi : Integrable (fun s => ‖v s‖^2)) (hgi : Integrable (fun s => ‖g s‖^2)) :
    Integrable (fun s => inner ℂ (v s) (g s)) := by
  apply ((hvi.add hgi).const_mul (1/2:ℝ)).mono' (hv.inner hg)
  refine ae_of_all _ fun s => (norm_inner_le_norm _ _).trans ?_
  change ‖v s‖*‖g s‖ ≤ (1/2:ℝ)*(‖v s‖^2+‖g s‖^2)
  nlinarith [sq_nonneg (‖v s‖-‖g s‖)]

private theorem positive_inverse_Lipschitz (κ : ℝ) (hκ : 0<κ) :
    LipschitzOnWith (Real.toNNReal (κ⁻¹^2)) (fun k : ℝ => k⁻¹) (Ici κ) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hx' := hκ.trans_le hx
  have hy' := hκ.trans_le hy
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (sq_nonneg _)]
  have e : x⁻¹-y⁻¹ = (y-x)/(x*y) := by field_simp [hx'.ne',hy'.ne']
  rw [e,abs_div,abs_sub_comm y x,abs_of_pos (mul_pos hx' hy')]
  calc
    |x-y|/(x*y) ≤ |x-y|/(κ*κ) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hκ hκ)
        (mul_le_mul hx hy hκ.le hx'.le)
    _ = _ := by ring

private theorem ac_primitive_sub (f : ℝ → ℝ) (hf : Integrable f) (a b c : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => c - ∫ u in a..t, f u) a b := by
  have h : LipschitzOnWith 0 (fun _ : ℝ => c) (uIcc a b) :=
    (LipschitzWith.const c).lipschitzOnWith
  exact h.absolutelyContinuousOnInterval.sub
    (hf.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)

private theorem auxiliary_halfline_fundamental
    (f F : ℝ → ℝ) (a : ℝ) (hI : Integrable f)
    (hAC : ∀ b, a≤b → AbsolutelyContinuousOnInterval F a b)
    (hd : ∀ᵐ s, a≤s → HasDerivAt F (-f s) s)
    (hlim : Tendsto F atTop (𝓝 0)) :
    (∫ s in Ioi a, f s)=F a := by
  have he : ∀ᶠ b : ℝ in atTop, (∫ s in a..b, f s)=F a-F b := by
    filter_upwards [eventually_ge_atTop a] with b hb
    have hij : (∫ s in a..b, deriv F s) = -(∫ s in a..b, f s) := by
      rw [←intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hd] with s h hs
      rw [uIoc_of_le hb] at hs
      exact (h hs.1.le).deriv
    rw [(hAC b hb).integral_deriv_eq_sub] at hij
    linarith
  have h₁ := intervalIntegral_tendsto_integral_Ioi a hI.integrableOn tendsto_id
  have h₂ : Tendsto (fun b : ℝ => (∫ s in a..b, f s)) atTop (𝓝 (F a)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x:=F a)).sub hlim).congr'
      (he.mono fun _ h=>h.symm)
  exact tendsto_nhds_unique h₁ h₂

theorem original_canonical_psi_readback
    (χ : ℝ) (v g : ℝ→G) (hχ : 0≤χ)
    (hv : AEStronglyMeasurable v volume) (hg : AEStronglyMeasurable g volume)
    (hvi : Integrable (fun s => ‖v s‖^2)) (hgi : Integrable (fun s => ‖g s‖^2))
    (hκ : 0<1-χ*(∫ s in Ioi (0:ℝ), ‖v s‖^2)) :
    let q := incidentQ χ v
    let R := incidentTail v g
    let X := releaseValue χ q R v g
    ∀ a, Integrable (fun s => inner ℂ (v s) (X s)/(q s:ℂ)) ∧
      (∫ s in Ioi a, inner ℂ (v s) (X s)/(q s:ℂ)) = R a/(q a:ℂ) := by
  intro q R X a
  let f : ℝ→ℂ := fun s => inner ℂ (v s) (g s)
  let κ := 1-χ*(∫ s in Ioi (0:ℝ), ‖v s‖^2)
  change 0<κ at hκ
  have hq (s : ℝ) : κ≤q s := by
    rcases le_or_gt 0 s with hs|hs
    · exact incidentQ_bound χ v hχ hvi.integrableOn s hs
    · have h₁ : 0 ≤ ∫ t in Ioi (0:ℝ), ‖v t‖^2 := integral_nonneg (fun _ => sq_nonneg _)
      have h₂ : (∫ t in (0:ℝ)..s, ‖v t‖^2) ≤ 0 := by
        rw [intervalIntegral.integral_symm]
        exact neg_nonpos.mpr (intervalIntegral.integral_nonneg hs.le (fun _ _ => sq_nonneg _))
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (h₂.trans h₁) hχ) _
  have hp (s : ℝ) : 0<q s := hκ.trans_le (hq s)
  have hqC : Continuous q := continuous_const.sub
    ((intervalIntegral.continuous_primitive (fun _ _ => hvi.intervalIntegrable) 0).const_mul χ)
  have hf : Integrable f := overlap_integrable_aux v g hv hg hvi hgi
  have hRE (a s : ℝ) : R s=R a-∫ t in a..s, f t := by
    have h := intervalIntegral.integral_interval_add_Ioi
      (hf.integrableOn (s:=Ioi a)) (hf.integrableOn (s:=Ioi s))
    change (∫ t in Ioi s, f t)=(∫ t in Ioi a, f t)-_
    rw [←h,add_sub_cancel_left]
  have hRC : Continuous R := by
    rw [show R = fun s => R 0-∫ t in 0..s, f t from funext (hRE 0)]
    exact continuous_const.sub (intervalIntegral.continuous_primitive
      (fun _ _ => hf.intervalIntegrable) 0)
  have hqa (b : ℝ) : AbsolutelyContinuousOnInterval q a b := by
    have h : q = fun s => q a - ∫ t in a..s, χ*‖v t‖^2 := by
      funext s
      unfold q incidentQ
      rw [intervalIntegral.integral_const_mul,←intervalIntegral.integral_add_adjacent_intervals
        (hvi.intervalIntegrable (a:=0) (b:=a)) (hvi.intervalIntegrable (a:=a) (b:=s))]
      ring
    rw [h]
    exact ac_primitive_sub _ (hvi.const_mul χ) a b (q a)
  have hre (b : ℝ) : AbsolutelyContinuousOnInterval (fun x => (R x).re) a b := by
    refine (ac_primitive_sub _ hf.re a b (R a).re).congr (fun x _ => ?_)
    change (R a).re - (∫ t in a..x, (f t).re) = (R x).re
    rw [hRE a x, Complex.sub_re]
    congr 1
    exact Complex.reCLM.intervalIntegral_comp_comm hf.intervalIntegrable
  have him (b : ℝ) : AbsolutelyContinuousOnInterval (fun x => (R x).im) a b := by
    refine (ac_primitive_sub _ hf.im a b (R a).im).congr (fun x _ => ?_)
    change (R a).im - (∫ t in a..x, (f t).im) = (R x).im
    rw [hRE a x, Complex.sub_im]
    congr 1
    exact Complex.imCLM.intervalIntegral_comp_comm hf.intervalIntegrable
  have hqinv (b : ℝ) : AbsolutelyContinuousOnInterval (fun s => (q s)⁻¹) a b :=
    (positive_inverse_Lipschitz κ hκ).comp_absolutelyContinuousOnInterval
      (fun x _ => hq x) (hqa b)
  have hqb : ∀ᵐ s, HasDerivAt q (-χ*‖v s‖^2) s := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hvi.locallyIntegrable] with s hs
    have ht : HasDerivAt (fun d : ℝ => ∫ t in 0..d, ‖v t‖^2) (‖v s‖^2) s := hs 0
    have h := (hasDerivAt_const s (1:ℝ)).sub (ht.const_mul χ)
    change HasDerivAt q (0 - χ * ‖v s‖^2) s at h
    rwa [zero_sub,←neg_mul] at h
  have hRb : ∀ᵐ s, HasDerivAt R (-f s) s := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hf.locallyIntegrable] with s hs
    rw [show R = fun u => R 0-∫ t in 0..u, f t from funext (hRE 0)]
    have h := (hasDerivAt_const s (R 0)).sub (hs 0)
    change HasDerivAt (fun u => R 0-∫ t in 0..u, f t) (0 - f s) s at h
    rwa [zero_sub] at h
  have hXm : AEStronglyMeasurable X volume := by
    have hc : Continuous (fun s => (χ:ℂ)*R s/(q s:ℂ)) := by
      apply (continuous_const.mul hRC).div (Complex.continuous_ofReal.comp hqC)
      intro s
      change (q s:ℂ) ≠ 0
      exact_mod_cast (hp s).ne'
    exact hg.sub (hc.aestronglyMeasurable.smul hv)
  have hXi : Integrable (fun s => ‖X s‖^2) :=
    actual_canonical_output_square_integrable χ v g hχ hv hg hvi hgi hκ
  let F : ℝ→ℂ := fun s => inner ℂ (v s) (X s)/(q s:ℂ)
  have hin : Integrable (fun s => inner ℂ (v s) (X s)) := overlap_integrable_aux v X hv hXm hvi hXi
  have hI : Continuous (fun s => (q s:ℂ)⁻¹) := by
    apply (Complex.continuous_ofReal.comp hqC).inv₀
    intro s
    change (q s:ℂ)≠0
    exact_mod_cast (hp s).ne'
  have hFm : AEStronglyMeasurable F volume := by
    unfold F
    simp only [div_eq_mul_inv]
    change AEStronglyMeasurable ((fun s => inner ℂ (v s) (X s)) * fun s => (q s:ℂ)⁻¹) volume
    exact (hv.inner hXm).mul hI.aestronglyMeasurable
  have hFi : Integrable F := by
    apply (hin.norm.const_mul κ⁻¹).mono' hFm
    refine ae_of_all _ fun s => ?_
    unfold F
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hp s).le, ←div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hκ (hq s)
  have dRe : ∀ᵐ s, a≤s → HasDerivAt (fun t => (R t).re/q t) (-(F s).re) s := by
    filter_upwards [hqb,hRb] with s hqs hrs _
    have h := tail_quotient_real χ q R v g s (hp s).ne' hqs
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hrs)
    simpa only [F,Complex.div_ofReal_re,neg_div] using h
  have dIm : ∀ᵐ s, a≤s → HasDerivAt (fun t => (R t).im/q t) (-(F s).im) s := by
    filter_upwards [hqb,hRb] with s hqs hrs _
    have h := tail_quotient_imag χ q R v g s (hp s).ne' hqs
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hrs)
    simpa only [F,Complex.div_ofReal_im,neg_div] using h
  have hRT : Tendsto R atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
  have hQL (L : ℂ→L[ℝ]ℝ) : Tendsto (fun s => L (R s)/q s) atTop (𝓝 0) := by
    have hL : Tendsto (fun s => L (R s)) atTop (𝓝 0) := by
      change Tendsto ((L : ℂ→ℝ) ∘ R) atTop (𝓝 0)
      simpa only [map_zero] using L.continuous.continuousAt.tendsto.comp hRT
    have H : Tendsto (fun s => |L (R s)|/κ) atTop (𝓝 0) := by
      simpa only [abs_zero,zero_div] using hL.abs.div_const κ
    have hB (s : ℝ) : |L (R s)/q s|≤|L (R s)|/κ := by
      rw [abs_div,abs_of_pos (hp s)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hκ (hq s)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [neg_zero] using H.neg) H
      (fun s => (abs_le.mp (hB s)).1) (fun s => (abs_le.mp (hB s)).2)
  refine ⟨hFi,Complex.ext ?_ ?_⟩
  · rw [Complex.div_ofReal_re]
    have h := auxiliary_halfline_fundamental (fun s => (F s).re)
      (fun s => (R s).re/q s) a hFi.re
      (fun b _ => by
        simp only [div_eq_mul_inv]
        change AbsolutelyContinuousOnInterval ((fun s => (R s).re) * fun s => (q s)⁻¹) a b
        exact (hre b).mul (hqinv b))
      dRe (hQL Complex.reCLM)
    exact (Complex.reCLM.integral_comp_comm hFi.integrableOn).symm.trans h
  · rw [Complex.div_ofReal_im]
    have h := auxiliary_halfline_fundamental (fun s => (F s).im)
      (fun s => (R s).im/q s) a hFi.im
      (fun b _ => by
        simp only [div_eq_mul_inv]
        change AbsolutelyContinuousOnInterval ((fun s => (R s).im) * fun s => (q s)⁻¹) a b
        exact (him b).mul (hqinv b))
      dIm (hQL Complex.imCLM)
    exact (Complex.imCLM.integral_comp_comm hFi.integrableOn).symm.trans h

#print axioms original_canonical_psi_readback
end
end SAQG.Release.Canonical
