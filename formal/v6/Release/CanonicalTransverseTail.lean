import Release.ActualIncomingProfiles
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Order.Polynomial

/-! §35, lines 9295–9308. Match the actual canonical positive q and the
measured spacelike response before testing the real transverse profile.
Real-axis decay is not inferred from the fractional threshold. The
polynomial exclusion applies even to complex polynomials restricted to
a real transverse momentum line; it does not assert the general
point-supported distribution classification theorem. -/
namespace SAQG.Release.CanonicalTransverseTail
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.ProfileThreshold SAQG.Release.ActualInverseMoments
open SAQG.Release.ActualIncomingProfiles
open scoped Topology Interval
noncomputable section
set_option maxHeartbeats 950000

def weight (b F : ℝ) (H : ℝ→ℝ) (s : ℝ) : ℝ :=
  gravWeight F H s + scalarWeight b F H s

def kineticMargin (χ b F : ℝ) (H : ℝ→ℝ) : ℝ :=
  1-χ*(∫ s in Ici (0:ℝ), weight b F H s)

theorem weight_nonneg (b F : ℝ) (H : ℝ→ℝ) (hF : 0<F) (s : ℝ) (hs : 0≤s) :
    0≤weight b F H s := by
  unfold weight gravWeight scalarWeight
  exact add_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _)
    (div_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (Real.rpow_nonneg hs _))))

theorem weight_integrable (b F : ℝ) (H : ℝ→ℝ) (hb : 0≤b) (hF : 0<F)
    (hH : Measurable H) (hI : IntegrableOn (fun s => H s^2) (Ici 0)) :
    IntegrableOn (weight b F H) (Ici 0) :=
  (gravWeight_integrable F H hI).add (scalarWeight_integrable b F H hb hF hH hI)

theorem canonicalQ_ge_margin (χ b F : ℝ) (H : ℝ→ℝ) (hχ : 0≤χ) (hF : 0<F)
    (hI : IntegrableOn (weight b F H) (Ici 0)) {s : ℝ} (hs : 0≤s) :
    kineticMargin χ b F H ≤ canonicalQ χ b F H s := by
  change 1-χ*(∫ w in Ici (0:ℝ), weight b F H w) ≤
    1-χ*(∫ w in 0..s, weight b F H w)
  rw [intervalIntegral.integral_of_le hs]
  have h : (∫ w in Ioc (0:ℝ) s, weight b F H w) ≤ (∫ w in Ici (0:ℝ), weight b F H w) :=
    setIntegral_mono_set hI
      ((ae_restrict_iff' measurableSet_Ici).2 (ae_of_all _ fun w hs=>weight_nonneg b F H hF w hs))
      (ae_of_all _ fun w hw => hw.1.le)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left h hχ) 1

theorem canonicalQ_tendsto_margin (χ b F : ℝ) (H : ℝ→ℝ)
    (hI : IntegrableOn (weight b F H) (Ici 0)) :
    Tendsto (canonicalQ χ b F H) atTop (𝓝 (kineticMargin χ b F H)) := by
  have h := tendsto_integral_Ico_integral_Ici (μ:= (volume : Measure ℝ))
    (f:=weight b F H) (0:ℝ) hI (tendsto_id : Tendsto id atTop atTop)
  have h' := Tendsto.const_sub 1 (h.const_mul χ)
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  change 1-χ*(∫ w in Ico (0:ℝ) s, weight b F H w) =
    1-χ*(∫ w in 0..s, weight b F H w)
  rw [intervalIntegral.integral_of_le hs,integral_Ico_eq_integral_Ioc]

theorem profile_log_coefficient (g χ b F C : ℝ) (H K : ℝ→ℝ) (hF : 0<F)
    (hI : IntegrableOn (weight b F H) (Ici 0))
    (hκ : 0<kineticMargin χ b F H)
    (hK : Tendsto (fun s => K s/Real.log s) atTop (𝓝 C))
    (hEq : ∀ s>0, F*s*H s = K s) :
    Tendsto (fun s => s*releaseProfile g χ b F H s/Real.log s) atTop
      (𝓝 (g*C/(F*kineticMargin χ b F H))) := by
  have h := (hK.const_mul g).div ((canonicalQ_tendsto_margin χ b F H hI).const_mul F)
    (mul_ne_zero hF.ne' hκ.ne')
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with s hs
  change g*(K s/Real.log s)/(F*canonicalQ χ b F H s)=s*releaseProfile g χ b F H s/Real.log s
  rw [← hEq s (zero_lt_one.trans hs),releaseProfile]
  by_cases hq : canonicalQ χ b F H s=0
  · simp [hq]
  · field_simp [hF.ne',hq,(Real.log_pos hs).ne']

theorem profile_tendsto_zero (g χ b F C : ℝ) (H K : ℝ→ℝ) (hF : 0<F)
    (hI : IntegrableOn (weight b F H) (Ici 0))
    (hκ : 0<kineticMargin χ b F H)
    (hK : Tendsto (fun s => K s/Real.log s) atTop (𝓝 C))
    (hEq : ∀ s>0, F*s*H s = K s) :
    Tendsto (releaseProfile g χ b F H) atTop (𝓝 0) := by
  have hLog : Tendsto (fun s : ℝ => Real.log s/s) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h := (profile_log_coefficient g χ b F C H K hF hI hκ hK hEq).mul hLog
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with s hs
  have hs₀ : s≠0 := (zero_lt_one.trans hs).ne'
  have hsL : Real.log s≠0 := (Real.log_pos hs).ne'
  field_simp

theorem transverse_scale_atTop (y : ℝ) (hy : 0<y) (hy' : y<1) :
    Tendsto (fun k : ℝ => k^2/(y*(1-y))) atTop atTop :=
  (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).atTop_div_const (mul_pos hy (sub_pos.mpr hy'))

private theorem polynomial_re_representative (P : Polynomial ℂ) :
    ∃ Q : Polynomial ℝ, ∀ x : ℝ, (P.eval (x:ℂ)).re=Q.eval x := by
  induction P using Polynomial.induction_on' with
  | add A B hA hB =>
    obtain ⟨QA,eA⟩ := hA
    obtain ⟨QB,eB⟩ := hB
    exact ⟨QA+QB,fun x=>by simp only [Polynomial.eval_add,Complex.add_re,eA,eB]⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial n a.re,fun x=>?_⟩
    simp only [Polynomial.eval_monomial,← Complex.ofReal_pow,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem decaying_nonzero_not_polynomial (f : ℝ→ℝ)
    (hf : Tendsto f atTop (𝓝 0)) (h₀ : f 0 ≠ 0) :
    ¬ ∃ P : Polynomial ℂ, ∀ x : ℝ, P.eval (x:ℂ)=(f x:ℂ) := by
  rintro ⟨P,hP⟩
  obtain ⟨Q,hQ⟩ := polynomial_re_representative P
  have h (x : ℝ) : f x = Q.eval x := by rw [← hQ, hP,Complex.ofReal_re]
  have hT : Tendsto Q.eval atTop (𝓝 (0:ℝ)) := hf.congr h
  have hzero := Polynomial.tendsto_atTop_nhds_iff.mp hT
  exact h₀ (by rw [h,hzero]; simp)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_canonical_transverse_tail (S : SpectralPort ι)
    (M x a b δ χ β y : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b)
    (hδ : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hχ : 0≤χ) (hβ : 0≤β)
    (hy : 0<y) (hy' : y<1) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let P := normalizedActualClamped Q
    let H := spacelikeH P
    let g := Real.sqrt (9/(960*Real.pi^2*F))
    0<kineticMargin χ β F H →
    let f := fun k : ℝ => releaseProfile g χ β F H (k^2/(y*(1-y)))
    (∀ s≥0, kineticMargin χ β F H≤canonicalQ χ β F H s) ∧
    (∀ k : ℝ, 0<f k) ∧
    Tendsto (fun s => s*releaseProfile g χ β F H s/Real.log s) atTop
      (𝓝 (g*(M*a*b/(16*Real.pi^2))/(F*kineticMargin χ β F H))) ∧
    Tendsto f atTop (𝓝 0) ∧
    ¬ ∃ P₀ : Polynomial ℂ, ∀ k : ℝ, P₀.eval (k:ℂ)=(f k:ℂ) := by
  intro Q F P H g hκ f
  have hF : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ
    hM hx ha hb hδ hg).1
  have hQ : Q.mu univ≠0 := by
    intro h0
    unfold F MixedInverse.physicalInertia at hF
    simp [Measure.real_def,h0] at hF
  have : IsFiniteMeasure Q.mu := Q.finite
  have : IsProbabilityMeasure P := normalized_actual_clamped_probability Q hQ
  have hMass : 0<Q.mu.real univ := ENNReal.toReal_pos hQ (measure_ne_top _ _)
  have hP : ∀ᵐ t ∂P, Q.minGap≤t := Measure.ae_smul_measure Q.gap _
  have hH := actual_spacelikeH_continuous P Q.minGap Q.gap_pos hP
  have hI := weight_integrable β F H hβ hF hH.measurable
    (actual_profile_sq_integrable S M x a b δ hM hx ha hb hδ hg)
  let K := pairKernelZ S.dynamics M x a b
  have hK : Tendsto (fun s => K s/Real.log s) atTop (𝓝 (M*a*b/(16*Real.pi^2))) := by
    simpa only [K,div_one] using MixedKernelLog.physical_pair_log_coefficient_scaled
      S M x a b δ 1 hM.le hx ha.le hb.le hδ hg zero_lt_one
  have hEq (s : ℝ) (hs : 0<s) : F*s*H s=K s := by
    change F*s*spacelikeH P s=K s
    rw [actual_spacelikeH_eq_average P Q.minGap s Q.gap_pos hs.le hP]
    unfold P normalizedActualClamped K
    rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
      pairKernel_single_shear_measure S M x a b δ s hx hδ hg hs.le]
    change F*s*((Q.mu.real univ)⁻¹*Q.response s)=s*(M/(32*Real.pi^2))*Q.response s
    unfold F MixedInverse.physicalInertia
    field_simp [Real.pi_ne_zero,hMass.ne']
  have hq (s : ℝ) (hs : 0≤s) : kineticMargin χ β F H≤canonicalQ χ β F H s :=
    canonicalQ_ge_margin χ β F H hχ hF hI hs
  have hp (k : ℝ) : 0<f k := by
    have hs : 0≤k^2/(y*(1-y)) := div_nonneg (sq_nonneg _) (mul_pos hy (sub_pos.mpr hy')).le
    change 0<g*H (k^2/(y*(1-y)))/canonicalQ χ β F H (k^2/(y*(1-y)))
    exact div_pos (mul_pos (Real.sqrt_pos.2 (by positivity))
      (actual_spacelikeH_pos P Q.minGap _ Q.gap_pos hs hP)) (hκ.trans_le (hq _ hs))
  have hf := (profile_tendsto_zero g χ β F _ H K hF hI hκ hK hEq).comp
    (transverse_scale_atTop y hy hy')
  exact ⟨hq,hp,profile_log_coefficient g χ β F _ H K hF hI hκ hK hEq,hf,
    decaying_nonzero_not_polynomial f hf (hp 0).ne'⟩

#print axioms canonicalQ_ge_margin
#print axioms canonicalQ_tendsto_margin
#print axioms profile_log_coefficient
#print axioms transverse_scale_atTop
#print axioms decaying_nonzero_not_polynomial
#print axioms actual_canonical_transverse_tail
end
end SAQG.Release.CanonicalTransverseTail
