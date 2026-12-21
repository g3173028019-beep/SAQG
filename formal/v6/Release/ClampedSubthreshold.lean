import Release.MeasuredTimelike
import Release.MixedInverse
import Dynamics.MixedPairBoundary

/-! Quantitative approach to the real timelike response strictly below
the positive clamped gap. The actual inverse imaginary part vanishes
uniformly on compact positive intervals below the true edge. -/
namespace SAQG.Release.ClampedSubthreshold
open MeasureTheory Set Filter SAQG.Full.Dynamics
open SAQG.Release.MeasuredTimelike
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

private theorem same_response (Q : PositiveShearMeasure) (M : ℝ) (z : ℂ) :
    clampedComplex Q M z = pairResponseComplex Q M z := by
  unfold clampedComplex pairResponseComplex
  rw [integral_const_mul]
  ring

private theorem divided_difference (z w : ℂ) (y : ℝ)
    (hz : (y:ℂ)+z ≠ 0) (hw : (y:ℂ)+w ≠ 0) :
    z*((y:ℂ)/((y:ℂ)+z))-w*((y:ℂ)/((y:ℂ)+w)) =
      (z-w)*(((y:ℂ)/((y:ℂ)+z))*((y:ℂ)/((y:ℂ)+w))) := by
  field_simp [hz,hw]
  ring

private theorem real_ratio_bound (a r s y : ℝ) (hr : r < a)
    (hs0 : 0 ≤ s) (hsr : s ≤ r) (hy : a ≤ y) :
    1 ≤ y/(y-s) ∧ y/(y-s) ≤ 1+r/(a-r) := by
  have hD : 0 < y-s := by linarith
  have hD₀ : 0 < a-r := sub_pos.mpr hr
  have hDD : a-r ≤ y-s := by linarith
  constructor
  · apply (le_div_iff₀ hD).2
    linarith
  · have h₁ : s/(y-s) ≤ r/(y-s) := div_le_div_of_nonneg_right hsr hD.le
    have h₂ : r/(y-s) ≤ r/(a-r) := div_le_div_of_nonneg_left (hs0.trans hsr) hD₀ hDD
    calc
      _ = 1+s/(y-s) := by field_simp [hD.ne']; ring
      _ ≤ _ := add_le_add le_rfl (h₁.trans h₂)

private theorem complex_resolvent_uniform (a r s ε y : ℝ) (hr : r < a)
    (hs0 : 0 ≤ s) (hsr : s ≤ r) (hy : a ≤ y) :
    ‖(y:ℂ)/((y:ℂ)+Boundary.denominator s ε 0)‖ ≤ 1+r/(a-r) := by
  have hys : 0 < y-s := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hRe : ((y:ℂ)+Boundary.denominator s ε 0).re = y-s := by
    simp [Boundary.denominator,Complex.sub_re,Complex.mul_re]
    ring
  have hDen : y-s ≤ ‖(y:ℂ)+Boundary.denominator s ε 0‖ := by
    have H := Complex.abs_re_le_norm ((y:ℂ)+Boundary.denominator s ε 0)
    rwa [hRe,abs_of_pos hys] at H
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy0]
  exact (div_le_div_of_nonneg_left hy0 hys hDen).trans (real_ratio_bound a r s y hr hs0 hsr hy).2

/-- The physical K at a positive strictly subthreshold probe energy
is a negative real, with a lower norm bound fixed by the measured inertia. -/
theorem clamped_subthreshold_real (Q : PositiveShearMeasure) (M a l r s : ℝ)
    (hM : 0 < M) (hl : 0 < l) (hr : r < a) (hs : s ∈ Icc l r)
    (hQ : ∀ᵐ y ∂Q.mu, a ≤ y) :
    let F := MixedInverse.physicalInertia Q M
    let K := clampedComplex Q M (-(s:ℂ))
    K.im = 0 ∧ F*l ≤ ‖K‖ := by
  intro F K
  let c := M/(32*Real.pi^2)
  have hc : 0<c := by unfold c; positivity
  have hs0 : 0 < s := hl.trans_le hs.1
  have Qfin := Q.finite
  have hb : Integrable (fun y : ℝ => y/(y-s)) Q.mu := by
    apply Integrable.of_bound (show Measurable (fun y : ℝ => y/(y-s)) by fun_prop).aestronglyMeasurable
      (1+r/(a-r))
    filter_upwards [hQ] with y hy
    obtain ⟨h₁,h₂⟩ := real_ratio_bound a r s y hr hs0.le hs.2 hy
    rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans h₁)]
    exact h₂
  have hResp : Q.mu.real univ ≤ Q.response (-s) := by
    have hi := integral_mono_ae (integrable_const (1:ℝ)) hb
      (hQ.mono fun y hy => (real_ratio_bound a r s y hr hs0.le hs.2 hy).1)
    rw [integral_const,smul_eq_mul,mul_one] at hi
    simpa only [PositiveShearMeasure.response,sub_eq_add_neg] using hi
  have hResp0 : 0 ≤ Q.response (-s) := ENNReal.toReal_nonneg.trans hResp
  have hK : K = ((-s*c*Q.response (-s):ℝ):ℂ) := by
    unfold K
    rw [same_response,← Complex.ofReal_neg,pairResponseComplex_euclidean]
  refine ⟨by rw [hK,Complex.ofReal_im],?_⟩
  rw [hK,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_pos hs0,
    abs_of_pos hc,abs_of_nonneg hResp0]
  calc
    F*l = (l*c)*Q.mu.real univ := by unfold F MixedInverse.physicalInertia c; ring
    _ ≤ (s*c)*Q.response (-s) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hs.1 hc.le) hResp ENNReal.toReal_nonneg (by positivity)

/-- The exact resolvent divided difference supplies a uniform linear
vertical error below the first clamped threshold, not a principal-value
assumption or a pointwise analytic continuation. -/
theorem clamped_subthreshold_vertical_difference (Q : PositiveShearMeasure)
    (M a l r s ε : ℝ) (hM : 0<M) (hl : 0<l) (hr : r<a) (hs : s ∈ Icc l r)
    (he : 0<ε) (hQ : ∀ᵐ y ∂Q.mu, a≤y) :
    let F := MixedInverse.physicalInertia Q M
    ‖clampedComplex Q M (Boundary.denominator s ε 0)-clampedComplex Q M (-(s:ℂ))‖
      ≤ (F*(1+r/(a-r))^2)*ε := by
  intro F
  let c := M/(32*Real.pi^2)
  let B := 1+r/(a-r)
  let z := Boundary.denominator s ε 0
  let w := -(s:ℂ)
  let V (ζ : ℂ) (y : ℝ) := (y:ℂ)/((y:ℂ)+ζ)
  let G (ζ : ℂ) (y : ℝ) := ζ*V ζ y
  have hc : 0<c := by unfold c; positivity
  have hs0 : 0<s := hl.trans_le hs.1
  have hR : 0≤r := hs0.le.trans hs.2
  have hgap : 0<a-r := sub_pos.mpr hr
  have hB : 0≤B := by unfold B; positivity
  have hW : w = Boundary.denominator s 0 0 := by simp [w,Boundary.denominator]
  have hZw : z-w = -(ε:ℂ)*Complex.I := by
    unfold z w Boundary.denominator
    push_cast
    ring
  have hZnorm : ‖z-w‖=ε := by
    rw [hZw,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
  have hGnorm (τ : ℝ) {y : ℝ} (hy : a≤y) : ‖V (Boundary.denominator s τ 0) y‖ ≤ B :=
    complex_resolvent_uniform a r s τ y hr hs0.le hs.2 hy
  have hRe (τ y : ℝ) : ((y:ℂ)+Boundary.denominator s τ 0).re = y-s := by
    simp [Boundary.denominator,Complex.sub_re,Complex.mul_re]
    ring
  have hNZ (τ y : ℝ) (hy : a≤y) : (y:ℂ)+Boundary.denominator s τ 0 ≠ 0 := by
    intro h
    have hR := hRe τ y
    rw [h,Complex.zero_re] at hR
    linarith [hs.2]
  have Qfin := Q.finite
  have hInt (τ : ℝ) : Integrable (G (Boundary.denominator s τ 0)) Q.mu := by
    apply Integrable.of_bound
      (show Measurable (G (Boundary.denominator s τ 0)) by unfold G V; fun_prop).aestronglyMeasurable
      (‖Boundary.denominator s τ 0‖*B)
    filter_upwards [hQ] with y hy
    unfold G
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hGnorm τ hy) (norm_nonneg _)
  have hNear : ∀ᵐ y ∂Q.mu, ‖G z y-G w y‖ ≤ ε*B^2 := by
    filter_upwards [hQ] with y hy
    have hNv : ‖V z y‖ ≤ B := hGnorm ε hy
    have hNw : ‖V w y‖ ≤ B := hW ▸ hGnorm 0 hy
    have hAlg : G z y-G w y = (z-w)*(V z y*V w y) :=
      divided_difference z w y (hNZ ε y hy) (by rw [hW]; exact hNZ 0 y hy)
    rw [hAlg,norm_mul,norm_mul,hZnorm,pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hNv hNw (norm_nonneg _) hB) he.le
  have hIntZ : Integrable (G z) Q.mu := hInt ε
  have hIntW : Integrable (G w) Q.mu := hW ▸ hInt 0
  have hI := norm_integral_le_of_norm_le (integrable_const (ε*B^2)) hNear
  rw [integral_const,smul_eq_mul] at hI
  change ‖clampedComplex Q M z-clampedComplex Q M w‖ ≤ F*B^2*ε
  calc
    ‖clampedComplex Q M z-clampedComplex Q M w‖ =
        c*‖∫ y : ℝ, G z y-G w y ∂Q.mu‖ := by
      unfold clampedComplex
      change ‖(c:ℂ)*(∫ y : ℝ, G z y ∂Q.mu)-(c:ℂ)*(∫ y : ℝ, G w y ∂Q.mu)‖ = _
      rw [integral_sub hIntZ hIntW,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    _ ≤ c*(Q.mu.real univ*(ε*B^2)) := mul_le_mul_of_nonneg_left hI hc.le
    _ = F*B^2*ε := by unfold F MixedInverse.physicalInertia c B; ring

/-- A uniform O(ε) bound for the actual reciprocal below threshold.
Neither an above-edge lower strip nor any assumption on the released
measure is used here. -/
theorem clamped_subthreshold_inverse_im_linear (Q : PositiveShearMeasure)
    (M a l r : ℝ) (hM : 0<M) (hF : 0<MixedInverse.physicalInertia Q M)
    (hl : 0<l) (hlr : l<r) (hr : r<a) (hQ : ∀ᵐ y ∂Q.mu, a≤y) :
    ∃ C>0, ∃ ε₀>0, ∀ s ∈ Icc l r, ∀ ε : ℝ, 0<ε → ε<ε₀ →
      ((clampedComplex Q M (Boundary.denominator s ε 0))⁻¹).im ≤ C*ε := by
  let F := MixedInverse.physicalInertia Q M
  let B := 1+r/(a-r)
  let A := F*B^2
  let β := F*l/2
  have hf : 0<F := hF
  have hb : 0<B := by
    unfold B
    have hr0 := hl.trans hlr
    have hd := sub_pos.mpr hr
    positivity
  have ha : 0<A := by unfold A; positivity
  have hβ : 0<β := by unfold β; positivity
  refine ⟨A/β^2,by positivity,β/A,by positivity,?_⟩
  intro s hs ε he he₀
  let K := clampedComplex Q M (Boundary.denominator s ε 0)
  let L := clampedComplex Q M (-(s:ℂ))
  have hIm0 : L.im=0 := (clamped_subthreshold_real Q M a l r s hM hl hr hs hQ).1
  have hNorm0 : F*l≤‖L‖ := (clamped_subthreshold_real Q M a l r s hM hl hr hs hQ).2
  have hDiff : ‖K-L‖≤A*ε := clamped_subthreshold_vertical_difference Q M a l r s ε hM hl hr hs he hQ
  have heA : A*ε≤β := by
    rw [mul_comm]
    exact ((lt_div_iff₀ ha).1 he₀).le
  have hNorm : β≤‖K‖ := by
    have H := norm_add_le (L-K) K
    rw [sub_add_cancel,norm_sub_rev] at H
    unfold β at heA ⊢
    linarith
  have hSq : β^2≤Complex.normSq K := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ hβ.le hNorm 2
  have hSq0 : 0<Complex.normSq K := (sq_pos_of_pos hβ).trans_le hSq
  have hI : -K.im≤A*ε := by
    have H := Complex.abs_im_le_norm (K-L)
    rw [Complex.sub_im,hIm0,sub_zero] at H
    exact (neg_le_abs _).trans (H.trans hDiff)
  change (K⁻¹).im ≤ A/β^2*ε
  rw [Complex.inv_im]
  calc
    _ ≤ A*ε/Complex.normSq K := div_le_div_of_nonneg_right hI hSq0.le
    _ ≤ A*ε/β^2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hβ) hSq
    _ = _ := by ring

#print axioms clamped_subthreshold_real
#print axioms clamped_subthreshold_vertical_difference
#print axioms clamped_subthreshold_inverse_im_linear

end
end SAQG.Release.ClampedSubthreshold
