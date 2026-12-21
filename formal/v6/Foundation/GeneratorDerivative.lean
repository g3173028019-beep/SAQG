import Foundation.PhaseIntertwiner
import Foundation.PlanarResolvent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Strong derivative on the full multiplication domain. The scalar
cyclic model alone would not imply this statement. -/
set_option autoImplicit false
namespace SAQG.Foundation.GeneratorDerivative
open MeasureTheory Filter Set
open scoped ENNReal Topology
open AreaHilbert LogPolar FibreHilbert PlanarFourier PhaseIntertwiner
open PlanarResolvent PhysicalContactSpectrum

noncomputable def symbol (p : ℝ×ℝ) : ℝ := -scale*p.1

theorem phase_as_symbol (t : ℝ) (p : ℝ×ℝ) :
    phase (-t) p.1 = Complex.exp (Complex.I * ((t * symbol p : ℝ) : ℂ)) := by
  unfold phase symbol scale
  congr 1
  push_cast
  ring

theorem phase_scalar_derivative (p : ℝ×ℝ) (q : ℂ) :
    HasDerivAt (fun t : ℝ => phase (-t) p.1 * q)
      ((Complex.I * (symbol p : ℂ))*q) 0 := by
  let b : ℂ := Complex.I * (symbol p : ℂ)
  have hb : HasDerivAt (fun t : ℝ => (t : ℂ) * b) b 0 := by
    have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
      simpa [Complex.real_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ))
    simpa using h.mul_const b
  have h := hb.cexp.mul_const q
  convert h using 1
  · funext t
    rw [phase_as_symbol]
    unfold b
    push_cast
    ring_nf
  · simp [b]

theorem phase_diff_bound (t : ℝ) (p : ℝ×ℝ) :
    ‖phase (-t) p.1 - 1‖ ≤ |t| * |symbol p| := by
  rw [phase_as_symbol, ← abs_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem phase_zero (ω : ℝ) : phase 0 ω = 1 := by simp [phase]

theorem cylPhase_zero (f : CylinderL2) : cylPhaseMul 0 f = f := by
  apply Lp.ext
  filter_upwards [cylPhaseMul_coe 0 f] with p h
  rw [h,phase_zero,one_mul]

theorem cylinder_strong_derivative {f g : CylinderL2}
    (hG : ∀ᵐ p ∂cyl, g p = (symbol p : ℂ)*f p) :
    HasDerivAt (fun t : ℝ => cylPhaseMul (-t) f) (Complex.I • g) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,neg_zero,cylPhase_zero]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let E : ℝ → CylinderL2 := fun t => t⁻¹ • (cylPhaseMul (-t) f - f) - Complex.I • g
  change Tendsto (fun t => ‖E t‖) (𝓝[≠] 0) (𝓝 0)
  let r : ℝ → (ℝ×ℝ) → ℂ := fun t p =>
    t⁻¹ • ((phase (-t) p.1 - 1)*f p) - Complex.I*g p
  have hRep (t : ℝ) : E t =ᵐ[cyl] r t := by
    let u := cylPhaseMul (-t) f
    filter_upwards [cylPhaseMul_coe (-t) f,Lp.coeFn_sub u f,
      Lp.coeFn_smul (t⁻¹ : ℝ) (u-f),Lp.coeFn_smul Complex.I g,
      Lp.coeFn_sub ((t⁻¹ : ℝ) • (u-f)) (Complex.I • g)] with p hU hS hT hI hE
    change (((t⁻¹ : ℝ) • (u-f)) - Complex.I • g) p = r t p
    rw [hE]
    change ((t⁻¹ : ℝ) • (u-f)) p - (Complex.I • g) p = r t p
    rw [hT,hI]
    change (t⁻¹ : ℝ) • (u-f) p - Complex.I * g p = r t p
    rw [hS]
    change (t⁻¹ : ℝ) • (u p-f p) - Complex.I * g p = r t p
    change u p = phase (-t) p.1 * f p at hU
    rw [hU]
    simp only [r,sub_mul,one_mul]
  have hd (t : ℝ) (ht : t ≠ 0) :
      ∀ᵐ p ∂cyl, ‖r t p‖^2 ≤ 4*‖g p‖^2 := by
    filter_upwards [hG] with p hp
    have hA : ‖g p‖ = |symbol p| * ‖f p‖ := by
      rw [hp,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hB : ‖t⁻¹ • ((phase (-t) p.1 - 1)*f p)‖ ≤ ‖g p‖ := by
      rw [norm_smul, norm_mul,Real.norm_eq_abs,abs_inv,hA]
      have h1 := mul_le_mul_of_nonneg_right (phase_diff_bound t p) (norm_nonneg (f p))
      calc
        _ ≤ |t|⁻¹ * ((|t| * |symbol p|) * ‖f p‖) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (abs_nonneg _))
        _ = _ := by rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht),one_mul]
    have hC : ‖r t p‖ ≤ 2*‖g p‖ := by
      calc
        _ ≤ ‖t⁻¹ • ((phase (-t) p.1-1)*f p)‖ + ‖Complex.I*g p‖ := norm_sub_le _ _
        _ ≤ _ := by rw [norm_mul,Complex.norm_I,one_mul,two_mul]; exact add_le_add_left hB _
    nlinarith [sq_le_sq' (by linarith [norm_nonneg (r t p),norm_nonneg (g p)]) hC]
  have hLim : ∀ᵐ p ∂cyl, Tendsto (fun t => ‖r t p‖^2) (𝓝[≠] 0) (𝓝 0) := by
    filter_upwards [hG] with p hp
    have H := (phase_scalar_derivative p (f p)).tendsto_slope_zero
    simp only [zero_add,neg_zero,phase_zero,one_mul] at H
    have hP : Complex.I*g p = (Complex.I * (symbol p : ℂ))*f p := by
      rw [hp,mul_assoc]
    have H' := H.sub (tendsto_const_nhds (x := Complex.I*g p))
    rw [hP, sub_self] at H'
    have H'' := H'.norm.pow 2
    simpa [r,sub_mul,one_mul,hp,mul_assoc] using H''
  have J := tendsto_integral_filter_of_dominated_convergence
    (μ := cyl) (F := fun t p => ‖r t p‖^2) (f := fun _ => (0 : ℝ))
    (fun p => 4*‖g p‖^2)
    (Eventually.of_forall (fun t =>
      (((Lp.stronglyMeasurable (E t)).measurable.norm.pow_const 2).aestronglyMeasurable).congr
        ((hRep t).mono (fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h))))
    (Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ ({0}ᶜ : Set ℝ)) (fun t ht =>
      (hd t ht).mono (fun p h => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h)))
    (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)).const_mul _)
    hLim
  have h2 : Tendsto (fun t => ‖E t‖^2) (𝓝[≠] 0) (𝓝 0) := by
    have hNorm (t : ℝ) : ‖E t‖^2 = ∫ p, ‖r t p‖^2 ∂cyl := by
      rw [lp_norm_sq]
      exact integral_congr_ae ((hRep t).mono (fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h))
    simpa only [hNorm,integral_zero] using J
  simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp h2

/-- Genuine strong derivative on every vector of the closed planar
spectral graph, with (e^{itL}) the negative log-radius translation. -/
theorem planar_dilation_strong_derivative {f g : PlanarL2}
    (h : (f,g) ∈ planarDilationGraph) :
    HasDerivAt (fun t : ℝ => planarShift (-t) f) (Complex.I • g) 0 := by
  change ∀ᵐ p ∂cyl, planeFourier g p = (symbol p : ℂ)*planeFourier f p at h
  have hD := cylinder_strong_derivative h
  let K := planeFourier.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hk := K.hasFDerivAt.comp_hasDerivAt 0 hD
  change HasDerivAt (fun t : ℝ => planeFourier.symm (cylPhaseMul (-t) (planeFourier f)))
    (planeFourier.symm (Complex.I • planeFourier g)) 0 at hk
  rw [map_smul,planeFourier.symm_apply_apply] at hk
  convert hk using 1
  funext t
  rw [← planarShift_fourier,planeFourier.symm_apply_apply]

end SAQG.Foundation.GeneratorDerivative
