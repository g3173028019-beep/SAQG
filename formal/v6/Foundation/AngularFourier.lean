import Foundation.LogPolar
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Right shift in log-radius with the Mathlib Fourier sign convention.
The tested formula for angular wavenumber k uses positive exp(i t k)
under x↦x+t. The 2π factor is absorbed into the definition of k,
not into the physical λ in the shifted energy. With the manuscript's
L=-D/ℏ=+i∂_u, exp(i t L) itself shifts by −t. Its Fourier multiplier
therefore has the opposite sign. The prepared Gaussian autocorrelation
is even (sech(−t)=sech t), so either convention produces the same real
cosine spectral measure. -/

set_option autoImplicit false
namespace SAQG.Foundation.AngularFourier
open MeasureTheory Set Filter
open GaussianContact LogPolar
open scoped FourierTransform RealInnerProductSpace

noncomputable def angularTransform (f : ℝ → ℂ) (k : ℝ) : ℂ :=
  𝓕 f (k/(2*Real.pi))

theorem rightShift_fourier (f : ℝ → ℂ) (t ω : ℝ) :
    𝓕 (fun u => f (u+t)) ω =
      Complex.exp ((2*Real.pi*(t*ω) : ℝ)*Complex.I) * 𝓕 f ω := by
  have h := VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    (volume : Measure ℝ) (innerₗ ℝ) f t
  have he := congrFun h ω
  change 𝓕 (fun u => f (u+t)) ω = _
  have hr : (innerₗ ℝ) t ω = t*ω := by simp [mul_comm]
  rw [hr, Circle.smul_def, Real.fourierChar_apply] at he
  exact he

theorem rightShift_angularTransform (f : ℝ → ℂ) (t k : ℝ) :
    angularTransform (fun u => f (u+t)) k =
      Complex.exp ((t*k : ℝ)*Complex.I) * angularTransform f k := by
  unfold angularTransform
  rw [rightShift_fourier]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have he : 2*Real.pi*(t*(k/(2*Real.pi))) = t*k := by field_simp
  rw [he]

/-- Pointwise conjugation formula for the exact Gaussian packet with
arbitrary genuine 2D slip, at every angle and radial angular frequency. -/
theorem gaussian_dilation_angularSymbol (a₁ a₂ w t θ k : ℝ) :
    angularTransform (fun u =>
      halfDensity (planarDil t (fun p => (packet a₁ a₂ w p : ℂ))) (u,θ)) k =
        Complex.exp ((t*k : ℝ)*Complex.I) *
          angularTransform (fun u => halfDensity (fun p => (packet a₁ a₂ w p : ℂ)) (u,θ)) k := by
  have he : (fun u => halfDensity (planarDil t (fun p => (packet a₁ a₂ w p : ℂ))) (u,θ)) =
    (fun u => halfDensity (fun p => (packet a₁ a₂ w p : ℂ)) (u+t,θ)) :=
      funext (fun u => halfDensity_intertwines _ t (u,θ))
  rw [he]
  exact rightShift_angularTransform (fun u => halfDensity (fun p => (packet a₁ a₂ w p : ℂ)) (u,θ)) t k

/-- Integrability of each log-radius slice of the physical Gaussian
at every angle, not just a formal transform of a distribution. -/
theorem gaussian_radial_L1 {w : ℝ} (hw : 0 < w) (a₁ a₂ θ : ℝ) :
    Integrable (fun u => halfDensity (fun p => (packet a₁ a₂ w p : ℂ)) (u,θ)) := by
  let c := 1/(8*w^2)
  let q := (Real.sqrt (2*Real.pi*w^2))⁻¹
  let B := q*Real.exp ((a₁^2+a₂^2)/(4*w^2))
  have hc : 0 < c := by dsimp [c]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hB : 0 < B := mul_pos hq (Real.exp_pos _)
  have hmajor := ((integrable_comp_exp (E := ℝ) (fun r =>
    Real.exp (-c*r^2))).2 (integrable_exp_neg_mul_sq hc).integrableOn).const_mul B
  refine hmajor.mono' ?_ ?_
  · have hp : Continuous (packet a₁ a₂ w) := by unfold packet; fun_prop
    exact (halfDensity_measurable (Complex.continuous_ofReal.comp hp).measurable).comp
      (measurable_id.prodMk measurable_const) |>.aestronglyMeasurable
  · filter_upwards with u
    let r := Real.exp u
    let x := r*Real.cos θ
    let y := r*Real.sin θ
    have hr : 0 < r := Real.exp_pos _
    have hxy : x^2+y^2 = r^2 := by
      dsimp [x,y]
      calc _ = r^2*(Real.sin θ^2 + Real.cos θ^2) := by ring
           _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
    have hx : x^2/2-a₁^2 ≤ (x-a₁)^2 := by nlinarith [sq_nonneg (x-2*a₁)]
    have hy : y^2/2-a₂^2 ≤ (y-a₂)^2 := by nlinarith [sq_nonneg (y-2*a₂)]
    have hD : r^2/2 - (a₁^2+a₂^2) ≤ (x-a₁)^2+(y-a₂)^2 := by linarith
    have hz : chart (u,θ) = (x,y) := rfl
    have he : Real.exp (-((x-a₁)^2+(y-a₂)^2)/(4*w^2)) ≤
        Real.exp ((a₁^2+a₂^2)/(4*w^2))*Real.exp (-c*r^2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have heq : ((a₁^2+a₂^2)/(4*w^2) + -c*r^2) = -(r^2/2-(a₁^2+a₂^2))/(4*w^2) := by
        dsimp [c]; ring
      rw [heq]
      exact div_le_div_of_nonneg_right (neg_le_neg hD) (by positivity)
    unfold halfDensity
    rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_real]
    have hpos : 0 < packet a₁ a₂ w (x,y) := by unfold packet; positivity
    rw [Real.norm_of_nonneg hpos.le]
    change r*(q*Real.exp (-((x-a₁)^2+(y-a₂)^2)/(4*w^2))) ≤ B*(r*Real.exp (-c*r^2))
    have hm := mul_le_mul_of_nonneg_left he (mul_pos hr hq).le
    unfold B
    linarith only [show r * (q * Real.exp (-((x-a₁)^2+(y-a₂)^2)/(4*w^2))) =
       (r*q)*Real.exp (-((x-a₁)^2+(y-a₂)^2)/(4*w^2)) by ring,
       show q*Real.exp ((a₁^2+a₂^2)/(4*w^2))*(r*Real.exp (-c*r^2)) =
         (r*q)*(Real.exp ((a₁^2+a₂^2)/(4*w^2))*Real.exp (-c*r^2)) by ring, hm]

end SAQG.Foundation.AngularFourier
