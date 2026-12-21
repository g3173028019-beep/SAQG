import Dynamics.Section16PoleForm
import Dynamics.Section16PoleMeasure
import Release.ScalarRetardedOscillator

/-! §16 common-speed retarded relative energy, for the exact
transmitted-pole measure. Fourier-transforming the original local
equation gives r=Y−h with source −(∂ₜ²+|p|²)h. Its response to an
integrable source has finite s-weighted form energy even though
the measure's first moment itself is infinite. No fixed-wave-number
estimate alone proves spatial support. -/
namespace SAQG.Full.Dynamics.Section16RetardedEnergy
open MeasureTheory Set Filter SAQG.Quantum
open Section16PoleForm Section16PoleMeasure SAQG.Release.ScalarRetardedOscillator
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

def retardedRelative (p t : ℝ) (source : ℝ→ℝ) (s : ℝ) : ℝ :=
  ∫ τ in Icc 0 t, retarded p s (t-τ)*source τ

theorem original_record_relative_source (p s Y h Yₜₜ hₜₜ : ℝ)
    (hEq : Yₜₜ+(p^2+s)*Y=s*h) :
    (Yₜₜ-hₜₜ)+(p^2+s)*(Y-h)=-(hₜₜ+p^2*h) := by
  linear_combination hEq

theorem retardedRelative_before_source (p t s : ℝ) (source : ℝ→ℝ) (ht : t<0) :
    retardedRelative p t source s=0 := by
  unfold retardedRelative
  rw [Icc_eq_empty (not_le_of_gt ht),Measure.restrict_empty,integral_zero_measure]

theorem retarded_sqrt_mass_bound (p s t : ℝ) (hs : 0<s) :
    |Real.sqrt s*retarded p s t|≤1 := by
  have hω : 0<Real.sqrt (p^2+s) := Real.sqrt_pos.2 (by positivity)
  have hx : Real.sqrt s≤Real.sqrt (p^2+s) := Real.sqrt_le_sqrt (by linarith [sq_nonneg p])
  unfold retarded
  rw [sine_eq_div hω.ne',abs_mul,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos hω]
  calc
    Real.sqrt s*(|Real.sin (Real.sqrt (p^2+s)*max t 0)|/Real.sqrt (p^2+s)) ≤
        Real.sqrt s*(1/Real.sqrt (p^2+s)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hω.le) (Real.sqrt_nonneg _)
    _ ≤ 1 := by rw [mul_one_div,div_le_one hω]; exact hx

theorem retarded_relative_measurable (p t : ℝ) {source : ℝ→ℝ} (hM : Measurable source) :
    Measurable (retardedRelative p t source) := by
  let F := fun q : ℝ×ℝ=>retarded p q.1 (t-q.2)*source q.2
  have H : Continuous (fun q : ℝ×ℝ=>(p,q.1,t-q.2)) := by fun_prop
  have hF : Measurable F := (retarded_joint_continuous.comp H).measurable.mul (hM.comp measurable_snd)
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

theorem retarded_relative_weighted_bound (p t s : ℝ) (hs : 0<s)
    {source : ℝ→ℝ} (hM : Measurable source) (hI : IntegrableOn source (Icc 0 t)) :
    |Real.sqrt s*retardedRelative p t source s|≤∫ τ in Icc 0 t, |source τ| := by
  let F := fun τ=>Real.sqrt s*(retarded p s (t-τ)*source τ)
  have hP : Continuous (fun τ : ℝ=>(p,s,t-τ)) := by fun_prop
  have hF : Measurable F := measurable_const.mul
    ((retarded_joint_continuous.comp hP).measurable.mul hM)
  have hB (τ : ℝ) : ‖F τ‖≤‖source τ‖ := by
    change ‖Real.sqrt s*(retarded p s (t-τ)*source τ)‖≤‖source τ‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,← mul_assoc,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (retarded_sqrt_mass_bound p s (t-τ) hs)
  have hInt : IntegrableOn F (Icc 0 t) := hI.norm.mono' hF.aestronglyMeasurable
    (.of_forall hB)
  unfold retardedRelative
  rw [← integral_const_mul]
  change |∫ τ in Icc 0 t, F τ|≤_
  exact (norm_integral_le_integral_norm F).trans
    (by simpa only [Real.norm_eq_abs] using
      integral_mono_ae hInt.norm hI.norm (.of_forall hB))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_retarded_relative_finite_weighted_energy (S : SpectralPort ι) (δ x a b p t : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2)
    {source : ℝ→ℝ} (hM : Measurable source) (hI : IntegrableOn source (Icc 0 t)) :
    let P := actualPoleMeasure S x a b δ hd hg
    weightedSquare P.mu (retardedRelative p t source)<∞ := by
  intro P
  let _ : IsFiniteMeasure P.mu := P.finite
  let C := ∫ τ in Icc 0 t, |source τ|
  have hC : 0≤C := integral_nonneg (fun τ=>abs_nonneg _)
  unfold weightedSquare
  have H : (∫⁻ s, ENNReal.ofReal (s*retardedRelative p t source s^2) ∂P.mu) ≤
      ∫⁻ _ : ℝ, ENNReal.ofReal (C^2) ∂P.mu := by
    apply lintegral_mono_ae
    filter_upwards [P.gap] with s hS
    have hs := P.gap_pos.trans_le hS
    have hb := retarded_relative_weighted_bound p t s hs hM hI
    apply ENNReal.ofReal_le_ofReal
    have H₁ := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs,mul_pow,Real.sq_sqrt hs.le] at H₁
    exact H₁
  exact H.trans_lt (by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

#print axioms original_record_relative_source
#print axioms retardedRelative_before_source
#print axioms retarded_sqrt_mass_bound
#print axioms retarded_relative_measurable
#print axioms actual_retarded_relative_finite_weighted_energy
end
end SAQG.Full.Dynamics.Section16RetardedEnergy
