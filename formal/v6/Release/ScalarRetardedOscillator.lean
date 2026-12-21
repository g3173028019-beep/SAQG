import Release.RetardedDirectIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Exact Minkowski Fourier fibre, in wave-number units
`|p|²+massSq` with massSq the mass square. This is the retarded second-order
sine solution with zero displacement and unit velocity, not the
positive-frequency phase. No spatial support is inferred from the
single-mode equation. -/
namespace SAQG.Release.ScalarRetardedOscillator
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def sine (ω t : ℝ) : ℝ := t * Real.sinc (ω*t)
def retarded (p massSq t : ℝ) : ℝ := sine (Real.sqrt (p^2+massSq)) (max t 0)

theorem sine_eq_div {ω : ℝ} (hw : ω ≠ 0) (t : ℝ) :
    sine ω t = Real.sin (ω*t)/ω := by
  by_cases ht : t = 0
  · simp [ht,sine]
  · rw [sine, Real.sinc_of_ne_zero (mul_ne_zero hw ht)]
    field_simp

theorem sine_differentiates (ω t : ℝ) :
    HasDerivAt (sine ω) (Real.cos (ω*t)) t := by
  by_cases hw : ω = 0
  · subst ω
    have he : sine 0 = id := by
      funext y
      simp [sine,Real.sinc_zero]
    simpa only [he,zero_mul,Real.cos_zero] using (hasDerivAt_id t)
  · rw [funext (sine_eq_div hw)]
    have H := ((Real.hasDerivAt_sin (ω*t)).comp t
      ((hasDerivAt_id t).const_mul ω)).div_const ω
    change HasDerivAt (fun x => Real.sin (ω*x)/ω) (Real.cos (ω*t)*(ω*1)/ω) t at H
    have he : Real.cos (ω*t)*(ω*1)/ω = Real.cos (ω*t) := by field_simp
    rw [he] at H
    exact H

theorem sine_second_order (ω t : ℝ) :
    HasDerivAt (deriv (sine ω)) (-(ω^2) * sine ω t) t := by
  have h : deriv (sine ω) = fun u => Real.cos (ω*u) :=
    funext fun u => (sine_differentiates ω u).deriv
  rw [h]
  have H := (Real.hasDerivAt_cos (ω*t)).comp t ((hasDerivAt_id t).const_mul ω)
  change HasDerivAt (fun x => Real.cos (ω*x)) (-Real.sin (ω*t)*(ω*1)) t at H
  convert H using 1
  by_cases hw : ω = 0
  · simp [hw]
  · rw [sine_eq_div hw]
    field_simp

theorem retarded_oscillator (p massSq : ℝ) (hmass : 0 ≤ massSq) :
    (∀ t ≤ 0, retarded p massSq t = 0) ∧
    HasDerivAt (sine (Real.sqrt (p^2+massSq))) 1 0 ∧
    (∀ t > 0, retarded p massSq t = sine (Real.sqrt (p^2+massSq)) t) ∧
    (∀ t, HasDerivAt (deriv (sine (Real.sqrt (p^2+massSq))))
      (-(p^2+massSq)*sine (Real.sqrt (p^2+massSq)) t) t) := by
  refine ⟨fun t ht => by simp [retarded,max_eq_right ht,sine], ?_,
    fun t ht => by simp [retarded,max_eq_left ht.le], ?_⟩
  · simpa using sine_differentiates (Real.sqrt (p^2+massSq)) 0
  · intro t
    have H := sine_second_order (Real.sqrt (p^2+massSq)) t
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg p) hmass)] at H
    exact H

theorem retarded_joint_continuous : Continuous (fun z : ℝ × ℝ × ℝ => retarded z.1 z.2.1 z.2.2) := by
  unfold retarded sine
  apply (continuous_snd.comp continuous_snd).max continuous_const |>.mul
  exact Real.continuous_sinc.comp (by fun_prop)

theorem retarded_uniform (p massSq t : ℝ) : ‖retarded p massSq t‖ ≤ max t 0 := by
  rw [retarded,sine, norm_mul, Real.norm_of_nonneg (le_max_right t 0), Real.norm_eq_abs]
  exact mul_le_of_le_one_right (le_max_right t 0) (Real.abs_sinc_le_one _)

theorem retarded_integral_mass (μ : Measure ℝ) [IsFiniteMeasure μ] (p t : ℝ) :
    Integrable (fun massSq => retarded p massSq t) μ ∧
    ‖∫ massSq, retarded p massSq t ∂μ‖ ≤ μ.real univ * max t 0 := by
  have hc : Continuous (fun massSq : ℝ => (p, massSq, t)) := by fun_prop
  have hm := (retarded_joint_continuous.comp hc).aestronglyMeasurable (μ := μ)
  obtain ⟨h, hh⟩ := RetardedDirectIntegral.assembly_integrable_bound
    (fun massSq u => retarded p massSq u) t (fun _ => max t 0) (integrable_const _)
    hm (ae_of_all μ fun massSq => retarded_uniform p massSq t)
  exact ⟨h, by simpa [RetardedDirectIntegral.assemble,smul_eq_mul] using hh⟩

#print axioms retarded_oscillator
#print axioms retarded_joint_continuous
#print axioms retarded_uniform
#print axioms retarded_integral_mass
end
end SAQG.Release.ScalarRetardedOscillator
