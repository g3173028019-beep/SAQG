import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! The §21 negative principal kinetic argument with a real envelope and an
actual center plane phase. The load law is held fixed independently of n. -/
namespace SAQG.Full.Dynamics
open Filter MeasureTheory
noncomputable section
set_option maxHeartbeats 800000

def phasedCentre (u : ℝ → ℝ) (n q : ℝ) : ℂ :=
  Complex.exp (((n*q:ℝ):ℂ)*Complex.I) * (u q : ℂ)

theorem phasedCentre_density (u : ℝ → ℝ) (n q : ℝ) :
    ‖phasedCentre u n q‖^2 = (u q)^2 := by
  rw [phasedCentre, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem phasedCentre_deriv_density (u : ℝ → ℝ) (q n : ℝ)
    (hu : DifferentiableAt ℝ u q) :
    ‖deriv (phasedCentre u n) q‖^2 = (deriv u q)^2+n^2*(u q)^2 := by
  have hp : HasDerivAt (fun t : ℝ => (((n*t:ℝ):ℂ)*Complex.I))
      ((n:ℂ)*Complex.I) q :=
    by simpa only [id_eq, mul_one] using
      ((hasDerivAt_id q).const_mul n).ofReal_comp.mul_const Complex.I
  have he := (Complex.hasDerivAt_exp _).comp q hp
  have H := (he.mul hu.hasDerivAt.ofReal_comp).deriv
  rw [show deriv (phasedCentre u n) q = _ from H]
  simp only [Function.comp_apply]
  have Hfac :
      Complex.exp (((n*q:ℝ):ℂ)*Complex.I) * ((n:ℂ)*Complex.I) * Complex.ofReal (u q) +
      Complex.exp (((n*q:ℝ):ℂ)*Complex.I) * Complex.ofReal (deriv u q) =
      Complex.exp (((n*q:ℝ):ℂ)*Complex.I) *
        (Complex.ofReal (deriv u q) + Complex.ofReal (n*u q)*Complex.I) := by
    push_cast
    ring
  rw [Hfac]
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero]
  ring

/-- For a packet localized in a separated negative interval the actual
inverse coefficient is strictly negative on its unchanged load law. A
fixed finite potential/load cost cannot bound the principal form below. -/
theorem fixed_load_principal_kinetic_tendsTo_bot {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (η : Measure ℝ)
    (residual : X → ℝ) (u : ℝ → ℝ) (V : ℝ)
    (hres : ∀ᵐ x ∂μ, residual x < 0)
    (hi : Integrable (fun x => (residual x)⁻¹) μ)
    (hu : Differentiable ℝ u)
    (hN : Integrable (fun q => (u q)^2) η)
    (hD : Integrable (fun q => (deriv u q)^2) η)
    (hunit : (∫ q, (u q)^2 ∂η) = 1) :
    Tendsto (fun n : ℝ =>
      (∫ x, (∫ q, (residual x)⁻¹ * ‖deriv (phasedCentre u n) q‖^2 ∂η) ∂μ)+V)
      atTop atBot := by
  let c := ∫ x, (residual x)⁻¹ ∂μ
  let d := ∫ q, (deriv u q)^2 ∂η
  have hc : c < 0 := by
    have hpos : 0 < ∫ x, -(residual x)⁻¹ ∂μ := by
      apply (integral_pos_iff_support_of_nonneg_ae
        (hres.mono fun x hx => (neg_pos.mpr (inv_lt_zero'.mpr hx)).le) hi.neg).mpr
      have hS : Function.support (fun x => -(residual x)⁻¹) =ᵐ[μ] Set.univ :=
        hres.mono fun x hx => iff_true_intro (neg_pos.mpr (inv_lt_zero'.mpr hx)).ne'
      rw [measure_congr hS, measure_univ]
      exact zero_lt_one
    rw [integral_neg] at hpos
    exact neg_pos.mp hpos
  have he (n : ℝ) :
      (∫ x, (∫ q, (residual x)⁻¹ * ‖deriv (phasedCentre u n) q‖^2 ∂η) ∂μ)+V =
        c*n^2+(c*d+V) := by
    have hinner (x : X) :
        (∫ q, (residual x)⁻¹ * ‖deriv (phasedCentre u n) q‖^2 ∂η) =
          (residual x)⁻¹*(d+n^2) := by
      simp_rw [fun q => phasedCentre_deriv_density u q n (hu q)]
      rw [integral_const_mul, integral_add hD (hN.const_mul _),
        integral_const_mul, hunit, mul_one]
    simp_rw [hinner]
    rw [integral_mul_const]
    change c*(d+n^2)+V = _
    ring
  simp_rw [he]
  have hcq := (tendsto_pow_atTop (α:=ℝ) (n:=2) (by decide)).const_mul_atTop_of_neg hc
  apply tendsto_atBot.2
  intro a
  filter_upwards [(tendsto_atBot.1 hcq) (a-(c*d+V))] with x hx
  linarith

#print axioms phasedCentre_density
#print axioms phasedCentre_deriv_density
#print axioms fixed_load_principal_kinetic_tendsTo_bot
end
end SAQG.Full.Dynamics
