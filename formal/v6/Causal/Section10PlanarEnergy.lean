import Causal.Section10HarmonicRadialEnergy
import Foundation.LogPolar
import Mathlib.MeasureTheory.Integral.Prod

/-! §10.4: actual original planar kinetic and radius-square quadratic
forms imply the two radial form terms on a.e. angular ray. Here the
incoming planar representative is C¹; this theorem does not identify a
weak radial representative for every element of the closed form domain. -/
open MeasureTheory Filter Set
open scoped ENNReal
open SAQG.Foundation.LogPolar
namespace SAQG.Causal.Section10
set_option autoImplicit false
noncomputable section

def actualEndpointRadius (q : ℝ × ℝ) : ℝ := Real.sqrt (q.1^2+q.2^2)

def planarRadialState (ψ : ℝ × ℝ → ℂ) (φ t : ℝ) : ℂ := ψ (chart (t,φ))
def planarRadialDerivative (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  fderiv ℝ ψ (chart p) (chart p)

theorem positive_log_polar_cartesian_radius (t φ : ℝ) :
    actualEndpointRadius (chart (t,φ)) = Real.exp t := by
  unfold actualEndpointRadius chart
  change Real.sqrt ((Real.exp t * Real.cos φ)^2+(Real.exp t * Real.sin φ)^2) = _
  have E : (Real.exp t * Real.cos φ)^2+(Real.exp t * Real.sin φ)^2 = (Real.exp t)^2 := by
    rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]
  rw [E,Real.sqrt_sq (Real.exp_pos _).le]

theorem original_cartesian_radial_chain_rule (ψ : ℝ × ℝ → ℂ)
    (C : ContDiff ℝ 1 ψ) (t φ : ℝ) :
    HasDerivAt (planarRadialState ψ φ) (planarRadialDerivative ψ (t,φ)) t := by
  have J : HasDerivAt (fun x : ℝ => chart (x,φ)) (chart (t,φ)) t := by
    exact (Real.hasDerivAt_exp t |>.mul_const (Real.cos φ)).prodMk
      (Real.hasDerivAt_exp t |>.mul_const (Real.sin φ))
  exact ((C.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t J

theorem original_radial_derivative_bounded_by_planar_kinetic (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    ‖planarRadialDerivative ψ p‖ ≤ Real.exp p.1 * ‖fderiv ℝ ψ (chart p)‖ := by
  have N : ‖chart p‖ ≤ Real.exp p.1 := by
    rw [Prod.norm_def,max_le_iff]
    change |Real.exp p.1 * Real.cos p.2|≤Real.exp p.1 ∧
      |Real.exp p.1 * Real.sin p.2|≤Real.exp p.1
    rw [abs_mul,abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact ⟨mul_le_of_le_one_right (Real.exp_pos _).le (abs_le.2 ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩),
      mul_le_of_le_one_right (Real.exp_pos _).le (abs_le.2 ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)⟩
  rw [mul_comm]
  exact ((fderiv ℝ ψ (chart p)).le_opNorm (chart p)).trans
    (mul_le_mul_of_nonneg_left N (norm_nonneg _))

private theorem memLp_chart_weighted (f : ℝ × ℝ → ℂ) (C : Continuous f)
    (F : MemLp f 2 volume) : MemLp (fun p => (Real.exp p.1:ℝ) • f (chart p)) 2 cyl := by
  have M := halfDensity_L2 C.measurable F
  refine MemLp.ae_eq ?_ M
  exact Eventually.of_forall fun p => by simp [halfDensity,Complex.real_smul]

theorem original_cartesian_forms_give_radial_forms_ae
    (ψ : ℝ × ℝ → ℂ) (C : ContDiff ℝ 1 ψ)
    (P : MemLp (fderiv ℝ ψ) 2 volume)
    (Q : MemLp (fun q => actualEndpointRadius q • ψ q) 2 volume) :
    ∀ᵐ φ ∂angles, RadialHarmonicForm (planarRadialState ψ φ) (fun t => planarRadialDerivative ψ (t,φ)) := by
  have MC : Continuous (fderiv ℝ ψ) := C.continuous_fderiv (by norm_num)
  have DK : Continuous (planarRadialDerivative ψ) :=
    (MC.comp chart_continuous).clm_apply chart_continuous
  have KK : MemLp (fun p => (Real.exp p.1:ℝ) • fderiv ℝ ψ (chart p)) 2 cyl := by
    have Kn := memLp_chart_weighted (fun q => (‖fderiv ℝ ψ q‖:ℂ))
      (Complex.continuous_ofReal.comp MC.norm)
      (P.norm.ofReal)
    refine Kn.norm.mono ((Real.continuous_exp.comp continuous_fst).smul (MC.comp chart_continuous)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun p => by
      simp [norm_smul,abs_of_nonneg (Real.exp_pos _).le]
  have KD : MemLp (planarRadialDerivative ψ) 2 cyl :=
    KK.mono DK.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact original_radial_derivative_bounded_by_planar_kinetic ψ p)
  have QC : Continuous (fun q => actualEndpointRadius q • ψ q) := by
    unfold actualEndpointRadius
    fun_prop
  have QD : MemLp (fun p => (Real.exp p.1:ℝ) • ((Real.exp p.1:ℝ) • ψ (chart p))) 2 cyl := by
    refine MemLp.ae_eq ?_ (memLp_chart_weighted _ QC Q)
    exact Eventually.of_forall fun ⟨t,φ⟩ => by
      change (Real.exp t:ℝ) • (actualEndpointRadius (chart (t,φ)) • ψ (chart (t,φ))) = _
      rw [positive_log_polar_cartesian_radius]
  have KDsq := (memLp_two_iff_integrable_sq_norm KD.aestronglyMeasurable).1 KD
  have QDsq := (memLp_two_iff_integrable_sq_norm QD.aestronglyMeasurable).1 QD
  have : SFinite angles := by unfold angles; infer_instance
  have Dslice := KDsq.prod_left_ae (μ:=volume) (ν:=angles)
  have Qslice := QDsq.prod_left_ae (μ:=volume) (ν:=angles)
  filter_upwards [Dslice,Qslice] with φ DH QH
  have Hc : Continuous (planarRadialState ψ φ) := C.continuous.comp
    (chart_continuous.comp (continuous_id.prodMk continuous_const))
  have DC : Continuous (fun t => planarRadialDerivative ψ (t,φ)) :=
    DK.comp (continuous_id.prodMk continuous_const)
  refine ⟨Hc,(memLp_two_iff_integrable_sq_norm DC.aestronglyMeasurable).2 DH,?_,?_⟩
  · intro a b
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => original_cartesian_radial_chain_rule ψ C t φ) (DC.intervalIntegrable a b)).symm
  · exact (memLp_two_iff_integrable_sq_norm
        ((Real.continuous_exp.smul (Real.continuous_exp.smul Hc)).aestronglyMeasurable)).2 QH

theorem original_cartesian_finite_forms_give_analytic_slices
    (ψ : ℝ × ℝ → ℂ) (C : ContDiff ℝ 1 ψ)
    (P : MemLp (fderiv ℝ ψ) 2 volume)
    (Q : MemLp (fun q => actualEndpointRadius q • ψ q) 2 volume) :
    ∀ᵐ φ ∂angles, PhysicalStripMoments (fun t => halfDensity ψ (t,φ)) := by
  filter_upwards [original_cartesian_forms_give_radial_forms_ae ψ C P Q] with φ H
  have T := actual_harmonic_forms_give_physical_strip _ _ H
  change PhysicalStripMoments (fun t => (Real.exp t:ℝ) • ψ (chart (t,φ))) at T
  simpa only [halfDensity,Complex.real_smul] using T

end
end SAQG.Causal.Section10

#print axioms SAQG.Causal.Section10.original_cartesian_radial_chain_rule
#print axioms SAQG.Causal.Section10.original_radial_derivative_bounded_by_planar_kinetic
#print axioms SAQG.Causal.Section10.original_cartesian_forms_give_radial_forms_ae
#print axioms SAQG.Causal.Section10.original_cartesian_finite_forms_give_analytic_slices
