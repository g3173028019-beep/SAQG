import Foundation.GeneratorDerivative
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Converse to the strong derivative construction: there are no
additional strong generator domain vectors. -/
set_option autoImplicit false
namespace SAQG.Foundation.GeneratorDomain
open MeasureTheory Filter Set
open scoped ENNReal Topology
open AreaHilbert LogPolar FibreHilbert PlanarFourier PhaseIntertwiner
open PlanarResolvent PhysicalContactSpectrum GeneratorDerivative

theorem phase_slope_rep (f : CylinderL2) (t : ℝ) :
    ((t⁻¹ : ℝ) • (cylPhaseMul (-t) f-f) : CylinderL2) =ᵐ[cyl] fun p =>
      t⁻¹ • (phase (-t) p.1*f p - f p) := by
  filter_upwards [cylPhaseMul_coe (-t) f,Lp.coeFn_sub (cylPhaseMul (-t) f) f,
    Lp.coeFn_smul (t⁻¹ : ℝ) (cylPhaseMul (-t) f-f)] with p h₁ h₂ h₃
  rw [h₃]
  change t⁻¹ • (cylPhaseMul (-t) f-f) p = _
  rw [h₂]
  change t⁻¹ • (cylPhaseMul (-t) f p-f p) = _
  rw [h₁]

theorem cylinder_strong_derivative_domain {f g : CylinderL2}
    (h : HasDerivAt (fun t : ℝ => cylPhaseMul (-t) f) (Complex.I • g) 0) :
    ∀ᵐ p ∂cyl, g p = (symbol p : ℂ)*f p := by
  let q : ℝ → CylinderL2 := fun t => t⁻¹ • (cylPhaseMul (-t) f-f)
  have hq : Tendsto q (𝓝[≠] 0) (𝓝 (Complex.I • g)) := by
    have H := h.tendsto_slope_zero
    simpa only [zero_add,neg_zero,cylPhase_zero] using H
  obtain ⟨ns,hns,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hq).exists_seq_tendsto_ae'
  have hS : ∀ᵐ p ∂cyl, ∀ n, q (ns n) p =
      (ns n)⁻¹ • (phase (-(ns n)) p.1*f p - f p) :=
    eventually_countable_forall.2 (fun n => phase_slope_rep f (ns n))
  filter_upwards [hS,hlim,Lp.coeFn_smul Complex.I g] with p hp ht hg
  have hscalar := (phase_scalar_derivative p (f p)).tendsto_slope_zero.comp hns
  simp only [zero_add,neg_zero,phase_zero,one_mul,Function.comp_def] at hscalar
  have hu : Tendsto (fun n => q (ns n) p) atTop
      (𝓝 ((Complex.I * (symbol p : ℂ))*f p)) :=
    hscalar.congr (fun n => (hp n).symm)
  have he := tendsto_nhds_unique ht hu
  rw [hg] at he
  change Complex.I*g p = (Complex.I * (symbol p : ℂ))*f p at he
  rw [mul_assoc] at he
  exact mul_left_cancel₀ Complex.I_ne_zero he

theorem exact_planar_dilation_generator_domain (f g : PlanarL2) :
    (f,g) ∈ planarDilationGraph ↔
      HasDerivAt (fun t : ℝ => planarShift (-t) f) (Complex.I • g) 0 := by
  refine ⟨planar_dilation_strong_derivative,?_⟩
  intro h
  let K := planeFourier.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hk := K.hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun t : ℝ => planeFourier (planarShift (-t) f))
    (planeFourier (Complex.I • g)) 0 at hk
  simp_rw [planarShift_fourier,map_smul] at hk
  exact cylinder_strong_derivative_domain hk

end SAQG.Foundation.GeneratorDomain
