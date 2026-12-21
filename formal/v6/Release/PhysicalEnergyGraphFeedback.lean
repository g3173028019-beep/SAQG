import Release.PhysicalMassHilbertGraph
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The graph-Hilbert energy component is the literal sum of the three
mass-weighted L² integrals in rev:massform. -/
namespace SAQG.Release.PhysicalMassHilbert
open MeasureTheory Set
open SAQG.Release.RecordMassGraph
open scoped ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000

private theorem l2_square (μ : Measure ℝ) (x : H μ) :
    ‖x‖^2 = ∫ t, ‖x t‖^2 ∂μ := by
  calc
    ‖x‖^2 = (inner ℂ x x).re := by simp [← Complex.ofReal_pow]
    _ = (∫ t, (‖x t‖^2 : ℝ) ∂μ) := by
      rw [MeasureTheory.L2.inner_def]
      have h : (fun t => inner ℂ (x t) (x t)) = (fun t => ((‖x t‖^2 : ℝ) : ℂ)) := by
        funext t
        exact (inner_self_eq_norm_sq_to_K (x t)).trans (Complex.ofReal_pow _ _).symm
      rw [h,integral_complex_ofReal,Complex.ofReal_re]

theorem l2_mass_square (μ : Measure ℝ) (x y : H μ)
    (hμ : ∀ᵐ t ∂μ, 0≤t) (h : ∀ᵐ t ∂μ, y t=(Real.sqrt t:ℂ)*x t) :
    ‖y‖^2 = ∫ t, t*‖x t‖^2 ∂μ := by
  rw [l2_square]
  apply integral_congr_ae
  filter_upwards [hμ,h] with t ht he
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt ht]

theorem physical_energy_integral (ν σ : Measure ℝ) (z : H ν) (χ : ℝ) (v : Incoming σ)
    (hκ : 0<1-χ*‖v‖^2) (hν : ∀ᵐ t ∂ν, 0≤t) (hσ : ∀ᵐ t ∂σ, 0≤t)
    (e : physicalEnergyGraph ν σ z χ v hκ) :
    let x := physicalShift ν σ z (incomingRaw σ v)
      (inputCoordinates ν σ χ v hκ (graphInput ν σ z χ v hκ e))
    ‖graphMass ν σ z χ v hκ e‖^2 =
      (∫ t, t*‖x.1 t‖^2 ∂ν)+(∫ s, s*‖x.2.1 s‖^2 ∂σ)+(∫ s, s*‖x.2.2 s‖^2 ∂σ) := by
  let X := inputCoordinates ν σ χ v hκ (graphInput ν σ z χ v hκ e)
  let x := physicalShift ν σ z (incomingRaw σ v) X
  let Y := graphMass ν σ z χ v hκ e
  let y := outputCoordinates ν σ Y
  have he : (X,y)∈shiftedEnergySubmodule ν σ z (incomingRaw σ v) := e.property
  have h : (x,y)∈diagonalEnergyGraph ν σ := he
  have h₁ := l2_mass_square ν x.1 y.1 hν h.1
  have h₂ := l2_mass_square σ x.2.1 y.2.1 hσ h.2.1
  have h₃ := l2_mass_square σ x.2.2 y.2.2 hσ h.2.2
  suffices ‖Y‖^2=‖y.1‖^2+‖y.2.1‖^2+‖y.2.2‖^2 by
    change ‖Y‖^2=_
    rw [this,h₁,h₂,h₃]
  rw [WithLp.prod_norm_sq_eq_of_L2 Y,WithLp.prod_norm_sq_eq_of_L2 Y.snd]
  change ‖y.1‖^2+(‖y.2.1‖^2+‖y.2.2‖^2)=_
  rw [add_assoc]

#print axioms physical_energy_integral
end
end SAQG.Release.PhysicalMassHilbert
