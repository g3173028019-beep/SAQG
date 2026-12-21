import Foundation.WessZuminoBox
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The complex-matrix trace representative yields a real Wess--Zumino
action. Level and orientation are external coefficients, as in the
manuscript; this does not fix the integral period normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino ComplexConjugate
namespace SAQG.Foundation.WessZumino

theorem cartan_im_zero (A B C : Mat3)
    (hA : star A = -A) (hB : star B = -B) (hC : star C = -C) :
    (cartan A B C).im = 0 := by
  have hBC : star (comm B C) = -comm B C := by
    unfold comm
    rw [star_sub,star_mul,star_mul,hB,hC,neg_mul_neg,neg_mul_neg]
    abel
  apply Complex.conj_eq_iff_im.mp
  change star (Matrix.trace (A * comm B C)) = Matrix.trace (A * comm B C)
  rw [← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose,
    star_mul,hBC,hA,neg_mul_neg,Matrix.trace_mul_comm]

theorem cubeDensity_im_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : SmoothSU3 E) (a b c x : E) : (cubeDensity U a b c x).im = 0 := by
  unfold cubeDensity
  rw [traceWedgeCube_eq,Complex.mul_im,cartan_im_zero _ _ _
    (current_skewHermitian U x a) (current_skewHermitian U x b) (current_skewHermitian U x c)]
  norm_num

theorem boxWZ_im_zero (U : SmoothSU3 VariationChart) (a b : Space3) (r : ℝ) :
    (boxWZ U a b r).im = 0 := by
  have hi : IntegrableOn (fun x => chartCube U (r,x)) (Icc a b) :=
    (((chartCube_contDiff U).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      isCompact_Icc)
  change Complex.imCLM (∫ x in Icc a b, chartCube U (r,x)) = 0
  rw [← Complex.imCLM.integral_comp_comm hi]
  have hf : (fun x : Space3 => Complex.imCLM (chartCube U (r,x))) = fun _ => (0 : ℝ) :=
    funext (fun x => cubeDensity_im_zero U _ _ _ (r,x))
  rw [hf,integral_zero]

noncomputable def orientedRealBoxWZ (level orientation : ℝ) (U : SmoothSU3 VariationChart)
    (a b : Space3) (r : ℝ) : ℝ := orientation * level * (boxWZ U a b r).re

/-- Actual real action variation, scaled by the (externally fixed)
level and orientation. A matching gauge/boundary completion is
additional data, not used by this local three-form calculation. -/
theorem orientedRealBoxWZ_hasDerivAt (level orientation : ℝ) (U : SmoothSU3 VariationChart)
    (a b : Space3) (hab : a ≤ b) (r : ℝ) :
    HasDerivAt (orientedRealBoxWZ level orientation U a b)
      (orientation * level * 3 * (boundaryFlux U r a b).re) r := by
  have hc := boxWZ_hasDerivAt U a b hab r
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hc
  have hs := hr.const_mul (orientation * level)
  change HasDerivAt (orientedRealBoxWZ level orientation U a b)
    (orientation * level * (3 * boundaryFlux U r a b).re) r at hs
  simpa [Complex.mul_re,mul_assoc] using hs

end SAQG.Foundation.WessZumino
