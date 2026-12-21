import Release.CanonicalSourceTails
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L2Space

/-! Pinned manuscript 9161–9368, equation at 9289–9300.
The running denominator and the tail are the original integrals, not input
smooth functions. The incident profiles need only be square integrable.
This computes the canonical instantaneous norm, not a causal emission law. -/
namespace SAQG.Release.Canonical
open Filter MeasureTheory Set Function
open scoped Topology Interval InnerProductSpace NNReal
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 600
set_option synthInstance.maxHeartbeats 2000

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

private theorem inverse_lipschitz_Ici (κ : ℝ) (hκ : 0 < κ) :
    LipschitzOnWith (Real.toNNReal (κ⁻¹ ^ 2)) (fun x : ℝ => x⁻¹) (Ici κ) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hx' := hκ.trans_le hx
  have hy' := hκ.trans_le hy
  rw [Real.dist_eq, Real.dist_eq]
  rw [Real.coe_toNNReal _ (show 0 ≤ κ⁻¹ ^ 2 from sq_nonneg _)]
  have e : x⁻¹ - y⁻¹ = (y-x)/(x*y) := by
    field_simp [hx'.ne', hy'.ne']
  rw [e, abs_div, abs_sub_comm y x, abs_of_pos (mul_pos hx' hy')]
  have h₁ : κ * κ ≤ x * y :=
    mul_le_mul hx hy hκ.le hx'.le
  calc
    |x - y| / (x*y) ≤ |x-y| / (κ*κ) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hκ hκ) h₁
    _ = _ := by ring

private theorem integrable_overlap_ae (v g : ℝ → G)
    (hv : AEStronglyMeasurable v volume) (hg : AEStronglyMeasurable g volume)
    (hvi : Integrable (fun t => ‖v t‖^2)) (hgi : Integrable (fun t => ‖g t‖^2)) :
    Integrable (fun t => inner ℂ (v t) (g t)) := by
  refine ((hvi.add hgi).const_mul (1/2:ℝ)).mono' (hv.inner hg) ?_
  refine ae_of_all _ fun t => (norm_inner_le_norm _ _).trans ?_
  change ‖v t‖*‖g t‖ ≤ (1/2:ℝ)*(‖v t‖^2+‖g t‖^2)
  nlinarith [sq_nonneg (‖v t‖-‖g t‖)]

private theorem tail_as_primitive {f : ℝ → ℂ} (hf : Integrable f) (s : ℝ) :
    (∫ t in Ioi s, f t) = (∫ t in Ioi (0:ℝ), f t) - ∫ t in 0..s, f t := by
  have h := intervalIntegral.integral_interval_add_Ioi
    (hf.integrableOn (s:=Ioi (0:ℝ))) (hf.integrableOn (s:=Ioi s))
  rw [←h,add_sub_cancel_left]

omit [InnerProductSpace ℂ G] in
private theorem q_global_lower (χ : ℝ) (v : ℝ→G) (hχ : 0 ≤ χ)
    (hv : Integrable (fun s => ‖v s‖^2)) (s : ℝ) :
    1-χ*(∫ t in Ioi (0:ℝ), ‖v t‖^2) ≤ incidentQ χ v s := by
  rcases le_or_gt 0 s with hs|hs
  · exact incidentQ_bound χ v hχ hv.integrableOn s hs
  · have h₁ : 0 ≤ ∫ t in Ioi (0:ℝ), ‖v t‖^2 :=
      integral_nonneg (fun _ => sq_nonneg _)
    have h₂ : (∫ t in (0:ℝ)..s, ‖v t‖^2) ≤ 0 := by
      rw [intervalIntegral.integral_symm]
      exact neg_nonpos.mpr (intervalIntegral.integral_nonneg hs.le (fun _ _ => sq_nonneg _))
    unfold incidentQ
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (h₂.trans h₁) hχ) _

private theorem real_primitive_ac (f : ℝ → ℝ) (hf : Integrable f)
    (a b : ℝ) (h : a ∈ uIcc a b) (c : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => c - ∫ t in a..x, f t) a b := by
  have hc : LipschitzOnWith 0 (fun _ : ℝ => c) (uIcc a b) :=
    LipschitzWith.const _ |>.lipschitzOnWith
  exact hc.absolutelyContinuousOnInterval.sub
    (hf.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral h)

/-- The actual triangular output is square integrable. -/
theorem actual_canonical_output_square_integrable (χ : ℝ) (v g : ℝ → G)
    (hχ : 0 ≤ χ) (hv : AEStronglyMeasurable v volume) (hg : AEStronglyMeasurable g volume)
    (hvi : Integrable (fun s => ‖v s‖^2)) (hgi : Integrable (fun s => ‖g s‖^2))
    (hκ : 0 < 1-χ*(∫ s in Ioi (0:ℝ), ‖v s‖^2)) :
    let q := incidentQ χ v
    let R := incidentTail v g
    Integrable (fun s => ‖releaseValue χ q R v g s‖^2) := by
  intro q R
  let f : ℝ → ℂ := fun s => inner ℂ (v s) (g s)
  let X := releaseValue χ q R v g
  let κ := 1-χ*(∫ t in Ioi (0:ℝ), ‖v t‖^2)
  change 0<κ at hκ
  have hf : Integrable f := integrable_overlap_ae v g hv hg hvi hgi
  have hq : ∀ s, κ ≤ q s := q_global_lower χ v hχ hvi
  have hq' (s : ℝ) : 0<q s := hκ.trans_le (hq s)
  have hqC : Continuous q := continuous_const.sub
    ((intervalIntegral.continuous_primitive (fun _ _ => hvi.intervalIntegrable) 0).const_mul χ)
  have hRE : ∀ s, R s=R 0-∫ t in 0..s, f t := tail_as_primitive hf
  have hRC : Continuous R := by
    rw [show R = fun s => R 0-∫ t in 0..s, f t from funext hRE]
    exact continuous_const.sub (intervalIntegral.continuous_primitive
      (fun _ _ => hf.intervalIntegrable) 0)
  let B := ∫ s : ℝ, ‖f s‖
  have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  have hRB (s : ℝ) : ‖R s‖ ≤ B := by
    apply (norm_integral_le_integral_norm _).trans
    exact setIntegral_le_integral hf.norm (ae_of_all _ fun _ => norm_nonneg _)
  let W : ℝ → ℂ := fun s => (χ:ℂ)*R s/(q s:ℂ)
  have hWC : Continuous W := by
    apply (continuous_const.mul hRC).div (Complex.continuous_ofReal.comp hqC)
    intro s
    change (q s : ℂ) ≠ 0
    exact_mod_cast (hq' s).ne'
  have hWB (s : ℝ) : ‖W s‖ ≤ χ*B/κ := by
    unfold W
    rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg hχ,Real.norm_of_nonneg (hq' s).le]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hRB s) hχ)
      (hq' s).le).trans (div_le_div_of_nonneg_left (mul_nonneg hχ hB) hκ (hq s))
  have hXm : AEStronglyMeasurable X volume := hg.sub (hWC.aestronglyMeasurable.smul hv)
  have hXi : Integrable (fun s => ‖X s‖^2) := by
    apply ((hgi.const_mul 2).add (hvi.const_mul (2*(χ*B/κ)^2))).mono'
      (hXm.norm.pow 2)
    refine ae_of_all _ fun s => ?_
    have hC : 0≤χ*B/κ := div_nonneg (mul_nonneg hχ hB) hκ.le
    have hT : ‖X s‖ ≤ ‖g s‖+(χ*B/κ)*‖v s‖ := by
      have h := norm_sub_le (g s) (W s • v s)
      rw [norm_smul] at h
      exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right (hWB s) (norm_nonneg (v s))) (‖g s‖))
    change ‖‖X s‖^2‖ ≤ 2*‖g s‖^2+(2*(χ*B/κ)^2)*‖v s‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) hT 2).trans ?_
    nlinarith [sq_nonneg (‖g s‖-(χ*B/κ)*‖v s‖)]
  exact hXi

/-- Exact flux identity for the actual half-line triangular change on all
square-integrable incident representatives, with no smoothness gate. -/
theorem actual_canonical_l2_identity (χ : ℝ) (v g : ℝ → G)
    (hχ : 0 ≤ χ) (hv : AEStronglyMeasurable v volume) (hg : AEStronglyMeasurable g volume)
    (hvi : Integrable (fun s => ‖v s‖^2)) (hgi : Integrable (fun s => ‖g s‖^2))
    (hκ : 0 < 1-χ*(∫ s in Ioi (0:ℝ), ‖v s‖^2)) :
    let q := incidentQ χ v
    let R := incidentTail v g
    IntegrableOn (fun s => ‖releaseValue χ q R v g s‖^2) (Ioi 0) ∧
      (∫ s in Ioi 0, ‖releaseValue χ q R v g s‖^2) =
        (∫ s in Ioi 0, ‖g s‖^2) - χ*Complex.normSq (R 0) := by
  intro q R
  let f : ℝ → ℂ := fun s => inner ℂ (v s) (g s)
  let X := releaseValue χ q R v g
  let κ := 1-χ*(∫ t in Ioi (0:ℝ), ‖v t‖^2)
  change 0<κ at hκ
  have hf : Integrable f := integrable_overlap_ae v g hv hg hvi hgi
  have hq : ∀ s, κ ≤ q s := q_global_lower χ v hχ hvi
  have hq' (s : ℝ) : 0<q s := hκ.trans_le (hq s)
  have hRE : ∀ s, R s=R 0-∫ t in 0..s, f t := tail_as_primitive hf
  have hqb : ∀ᵐ s, HasDerivAt q (-χ*‖v s‖^2) s := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hvi.locallyIntegrable] with s hs
    have hs' : HasDerivAt (fun d : ℝ => ∫ t in 0..d, ‖v t‖^2) (‖v s‖^2) s := hs 0
    change HasDerivAt (fun d : ℝ => 1-χ*(∫ t in 0..d, ‖v t‖^2)) (-χ*‖v s‖^2) s
    have h := (hasDerivAt_const s (1:ℝ)).sub (hs'.const_mul χ)
    change HasDerivAt (fun d : ℝ => 1-χ*(∫ t in 0..d, ‖v t‖^2))
      (0 - χ * ‖v s‖^2) s at h
    rwa [zero_sub,←neg_mul] at h
  have hRb : ∀ᵐ s, HasDerivAt R (-f s) s := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hf.locallyIntegrable] with s hs
    rw [show R = fun u => R 0-∫ t in 0..u, f t from funext hRE]
    have h := (hasDerivAt_const s (R 0)).sub (hs 0)
    change HasDerivAt (fun u => R 0-∫ t in 0..u, f t) (0 - f s) s at h
    rwa [zero_sub] at h
  have hXi : Integrable (fun s => ‖X s‖^2) :=
    actual_canonical_output_square_integrable χ v g hχ hv hg hvi hgi hκ
  refine ⟨hXi.integrableOn, ?_⟩
  have hd (s : ℝ) :
      AbsolutelyContinuousOnInterval (density χ q R) 0 s := by
    have ho : (0:ℝ) ∈ uIcc 0 s := left_mem_uIcc
    have hqa : AbsolutelyContinuousOnInterval q 0 s := by
      exact real_primitive_ac (fun t => χ*‖v t‖^2) (hvi.const_mul χ) 0 s ho 1 |>.congr
        (fun x _ => by simp only [q,incidentQ,intervalIntegral.integral_const_mul])
    have hre : AbsolutelyContinuousOnInterval (fun x => (R x).re) 0 s := by
      apply (real_primitive_ac (fun t => (f t).re) hf.re 0 s ho (R 0).re).congr
      intro x _
      change (R 0).re - (∫ t in 0..x, (f t).re) = (R x).re
      rw [hRE x, Complex.sub_re]
      congr 1
      exact Complex.reCLM.intervalIntegral_comp_comm hf.intervalIntegrable
    have him : AbsolutelyContinuousOnInterval (fun x => (R x).im) 0 s := by
      apply (real_primitive_ac (fun t => (f t).im) hf.im 0 s ho (R 0).im).congr
      intro x _
      change (R 0).im - (∫ t in 0..x, (f t).im) = (R x).im
      rw [hRE x, Complex.sub_im]
      congr 1
      exact Complex.imCLM.intervalIntegral_comp_comm hf.intervalIntegrable
    have hqaI := (inverse_lipschitz_Ici κ hκ).comp_absolutelyContinuousOnInterval
      (fun x _ => hq x) hqa
    convert (((hre.mul hre).add (him.mul him)).const_mul χ).mul hqaI using 1
    ext x
    simp [density,Complex.normSq_apply,div_eq_mul_inv]
  have he : ∀ᵐ s, deriv (density χ q R) s=‖X s‖^2-‖g s‖^2 := by
    filter_upwards [hqb, hRb] with s hqs hRs
    have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hRs)
    have hi := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hRs)
    exact (derivative_energy χ q R v g s (hq' s).ne' hqs hr hi).deriv
  have he' (s : ℝ) :
      (∫ t in 0..s, ‖X t‖^2) - (∫ t in 0..s, ‖g t‖^2) =
        density χ q R s - χ*Complex.normSq (R 0) := by
    rw [←intervalIntegral.integral_sub hXi.intervalIntegrable hgi.intervalIntegrable]
    rw [←intervalIntegral.integral_congr_ae (he.mono fun _ h _ => h)]
    rw [(hd s).integral_deriv_eq_sub]
    simp [density,q,incidentQ]
  have hRT : Tendsto R atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
  have hDT : Tendsto (density χ q R) atTop (𝓝 0) := by
    have H : Tendsto (fun s : ℝ => χ*Complex.normSq (R s)/κ) atTop (𝓝 0) := by
      simpa using ((Complex.continuous_normSq.continuousAt.tendsto.comp hRT).const_mul χ).div_const κ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
      (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall ?_)
    · intro s
      exact div_nonneg (mul_nonneg hχ (Complex.normSq_nonneg _)) (hq' s).le
    · intro s
      exact div_le_div_of_nonneg_left (mul_nonneg hχ (Complex.normSq_nonneg _)) hκ (hq s)
  have h₁ := (intervalIntegral_tendsto_integral_Ioi 0 hXi.integrableOn tendsto_id).sub
    (intervalIntegral_tendsto_integral_Ioi 0 hgi.integrableOn tendsto_id)
  have h₂ := (hDT.sub (tendsto_const_nhds (x := χ*Complex.normSq (R 0)))).congr
    (fun s => (he' s).symm)
  linarith [tendsto_nhds_unique h₁ h₂]

#print axioms actual_canonical_output_square_integrable
#print axioms actual_canonical_l2_identity
end
end SAQG.Release.Canonical
