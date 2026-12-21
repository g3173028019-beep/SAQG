import Release.MinkowskiAngularMoments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Actual spherical Fourier multiplier in three spatial dimensions.
The exact moment identities extend to continuous functions on the
bounded projected intervals via Weierstrass and ordinary Bochner
norm estimates, and hence to cosine and sine. -/
namespace SAQG.Release.MinkowskiSphere
open MeasureTheory Metric Set WithLp
open scoped ENNReal Interval InnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000

def uniformAxis : Measure ℝ :=
  ENNReal.ofReal (1/2:ℝ) • volume.restrict axialInterval

instance uniformAxis_probability : IsProbabilityMeasure uniformAxis := by
  constructor
  rw [uniformAxis,smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  have h : volume axialInterval = ENNReal.ofReal 2 := by
    rw [axialInterval,Real.volume_Icc]
    norm_num
  rw [h,← ENNReal.ofReal_mul (by norm_num : 0≤(1/2:ℝ))]
  norm_num

theorem axial_integral (f : ℝ→ℝ) :
    (∫ x, f x ∂uniformAxis) = (1/2:ℝ)*∫ z in axialInterval, f z := by
  rw [uniformAxis,integral_smul_measure,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul]

theorem axial_integrable (p : Space3) (f : ℝ→ℝ) (hf : Continuous f) :
    Integrable (fun x=>f (‖p‖*x)) uniformAxis := by
  unfold uniformAxis
  have hc : Continuous (fun x : ℝ => f (‖p‖*x)) := hf.comp (continuous_const.mul continuous_id)
  exact (hc.continuousOn.integrableOn_compact (show IsCompact axialInterval from isCompact_Icc)).smul_measure
    (by simp)

theorem sphere_integrable (p : Space3) (f : ℝ→ℝ) (hf : Continuous f) :
    Integrable (fun ω : Surface3 => f (inner ℝ p (ω:Space3))) unitSphereLaw := by
  have H : Continuous (fun ω : Surface3 => f (inner ℝ p (ω:Space3))) := by fun_prop
  exact H.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem angular_polynomial (p : Space3) (P : Polynomial ℝ) :
    (∫ ω : Surface3, P.eval (inner ℝ p (ω:Space3)) ∂unitSphereLaw) =
      ∫ z, P.eval (‖p‖*z) ∂uniformAxis := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Polynomial.eval_add]
    rw [integral_add (sphere_integrable p f.eval f.continuous) (sphere_integrable p g.eval g.continuous),
      integral_add (axial_integrable p f.eval f.continuous) (axial_integrable p g.eval g.continuous),hf,hg]
  | monomial n a =>
    simp only [Polynomial.eval_monomial,integral_const_mul]
    rw [angular_probability_moment,axial_integral]

theorem angular_continuous (p : Space3) (f : ℝ→ℝ) (hf : Continuous f) :
    (∫ ω : Surface3, f (inner ℝ p (ω:Space3)) ∂unitSphereLaw) =
      ∫ z, f (‖p‖*z) ∂uniformAxis := by
  let B := ‖p‖
  let S := ∫ ω : Surface3, f (inner ℝ p (ω:Space3)) ∂unitSphereLaw
  let A := ∫ z, f (B*z) ∂uniformAxis
  change S=A
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn (-B) B f hf.continuousOn (ε/2) (by positivity)
  let S₀ := ∫ ω : Surface3, P.eval (inner ℝ p (ω:Space3)) ∂unitSphereLaw
  let A₀ := ∫ z, P.eval (B*z) ∂uniformAxis
  have hEq : S₀=A₀ := angular_polynomial p P
  have hs (ω : Surface3) : inner ℝ p (ω:Space3)∈Icc (-B) B := by
    have hn : ‖(ω:Space3)‖=1 := by
      have H := ω.2
      rwa [mem_sphere,dist_zero_right] at H
    apply abs_le.mp
    have H := norm_inner_le_norm (𝕜:=ℝ) p (ω:Space3)
    rw [hn,mul_one,Real.norm_eq_abs] at H
    exact H
  have ha : ∀ᵐ z ∂uniformAxis, B*z∈Icc (-B) B := by
    have hz : ∀ᵐ z ∂uniformAxis, z∈axialInterval :=
      Measure.ae_smul_measure (ae_restrict_mem (show MeasurableSet axialInterval from measurableSet_Icc)) _
    filter_upwards [hz] with z hz
    constructor
    · simpa only [mul_neg,mul_one] using mul_le_mul_of_nonneg_left hz.1 (norm_nonneg p)
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left hz.2 (norm_nonneg p)
  have hs' : |S₀-S|≤ε/2 := by
    have H := norm_integral_le_of_norm_le_const (μ:=unitSphereLaw) (C:=ε/2)
      (f := fun ω : Surface3 => P.eval (inner ℝ p (ω:Space3))-f (inner ℝ p (ω:Space3)))
      (ae_of_all unitSphereLaw (fun ω => by
        simpa [Real.norm_eq_abs] using (hP _ (hs ω)).le))
    rw [integral_sub (sphere_integrable p P.eval P.continuous) (sphere_integrable p f hf)] at H
    simpa [S₀,S,Real.norm_eq_abs,Measure.real_def] using H
  have ha' : |A₀-A|≤ε/2 := by
    have H := norm_integral_le_of_norm_le_const (μ:=uniformAxis) (C:=ε/2)
      (f := fun z : ℝ => P.eval (B*z)-f (B*z))
      (ha.mono (fun z hz => by simpa [Real.norm_eq_abs] using (hP _ hz).le))
    rw [integral_sub (axial_integrable p P.eval P.continuous) (axial_integrable p f hf)] at H
    simpa [A₀,A,Real.norm_eq_abs,Measure.real_def] using H
  have hsplit : S-A=(S-S₀)+(A₀-A) := by rw [← hEq]; ring
  rw [hsplit]
  have hs'' : |S-S₀|≤ε/2 := by simpa [abs_sub_comm] using hs'
  exact (abs_add_le _ _).trans (by linarith)

theorem axis_cosine (k : ℝ) :
    (1/2:ℝ)*(∫ z in axialInterval, Real.cos (k*z))=Real.sinc k := by
  by_cases h : k=0
  · norm_num [h,Real.sinc_zero,axialInterval,Real.volume_real_Icc]
  · rw [axialInterval,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
        (show (-1:ℝ)≤1 by norm_num),
      intervalIntegral.integral_comp_mul_left Real.cos h,integral_cos,Real.sinc_of_ne_zero h]
    simp only [mul_one,mul_neg,Real.sin_neg,smul_eq_mul]
    field_simp
    ring

theorem axis_sine (k : ℝ) :
    (1/2:ℝ)*(∫ z in axialInterval, Real.sin (k*z))=0 := by
  by_cases h : k=0
  · simp [h]
  · rw [axialInterval,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
      (show (-1:ℝ)≤1 by norm_num),
      intervalIntegral.integral_comp_mul_left Real.sin h,integral_sin]
    simp

theorem spherical_sinc (p : Space3) (c : ℝ) :
    (∫ ω : Surface3, Complex.exp ((c*inner ℝ p (ω:Space3):ℝ)*Complex.I) ∂unitSphereLaw) =
      (Real.sinc (c*‖p‖):ℂ) := by
  have hf : Integrable (fun ω : Surface3 => Complex.exp
      ((c*inner ℝ p (ω:Space3):ℝ)*Complex.I)) unitSphereLaw := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop
  apply Complex.ext
  · have H := integral_re hf
    change (∫ ω : Surface3, (Complex.exp ((c*inner ℝ p (ω:Space3):ℝ)*Complex.I)).re ∂unitSphereLaw)
      = (∫ ω : Surface3, Complex.exp ((c*inner ℝ p (ω:Space3):ℝ)*Complex.I) ∂unitSphereLaw).re at H
    rw [← H,Complex.ofReal_re]
    have he (r : ℝ) : (Complex.exp ((r:ℂ)*Complex.I)).re=Real.cos r := by
      simp [Complex.exp_re,Complex.mul_re,Complex.mul_im]
    simp_rw [he]
    rw [angular_continuous p (fun x=>Real.cos (c*x)) (by fun_prop),
      axial_integral]
    simpa only [mul_assoc] using axis_cosine (c*‖p‖)
  · have H := integral_im hf
    change (∫ ω : Surface3, (Complex.exp ((c*inner ℝ p (ω:Space3):ℝ)*Complex.I)).im ∂unitSphereLaw)
      = (∫ ω : Surface3, Complex.exp ((c*inner ℝ p (ω:Space3):ℝ)*Complex.I) ∂unitSphereLaw).im at H
    rw [← H,Complex.ofReal_im]
    have he (r : ℝ) : (Complex.exp ((r:ℂ)*Complex.I)).im=Real.sin r := by
      simp [Complex.exp_im,Complex.mul_re,Complex.mul_im]
    simp_rw [he]
    rw [angular_continuous p (fun x=>Real.sin (c*x)) (by fun_prop),
      axial_integral]
    simpa only [mul_assoc] using axis_sine (c*‖p‖)

#print axioms angular_continuous
#print axioms spherical_sinc
end
end SAQG.Release.MinkowskiSphere
