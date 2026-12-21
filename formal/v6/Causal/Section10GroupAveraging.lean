import Causal.Section10CutHilbert
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! §10.3 actual group averaging on Hilbert-valued integrable test states.
The physical norm is the induced quotient seminorm (zero momentum
Fourier fibre), not the norm of a correlated tensor product vector. -/
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace FourierTransform
namespace SAQG.Causal.Section10
set_option autoImplicit false
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def cutFibre (f : ℝ → H) : H := ∫ t, f t

omit [CompleteSpace H] in
theorem original_zero_momentum_fibre (f : ℝ → H) :
    𝓕 f (0 : ℝ) = cutFibre f := by
  simp [Real.fourier_eq, cutFibre]

/-- In the undressed frame, translation averaging has the exact physical
inner product. Integrability is derived by the true product-Haar shear. -/
theorem original_translation_average_inner (f g : ℝ → H)
    (hf : Integrable f) (hg : Integrable g) :
    (∫ t : ℝ, ∫ x : ℝ, ⟪f x, g (x+t)⟫_ℂ) = ⟪cutFibre f, cutFibre g⟫_ℂ := by
  let μ : Measure ℝ := volume
  have A : Integrable (fun p : ℝ×ℝ => ⟪f p.1,g p.2⟫_ℂ) (μ.prod μ) :=
    hf.op_fst_snd (by fun_prop) ⟨1, fun x y => by
      simpa only [one_mul] using norm_inner_le_norm x y⟩ hg
  have B := (measurePreserving_prod_add_swap_right μ μ).integrable_comp_of_integrable A
  have C : Integrable (fun p : ℝ×ℝ => ⟪f p.2,g (p.2+p.1)⟫_ℂ) (μ.prod μ) := by
    simpa only [Function.comp_def, add_comm] using B
  rw [integral_integral_swap C]
  unfold cutFibre
  have hI (x : ℝ) : Integrable (fun t : ℝ => g (x+t)) :=
    (measurePreserving_add_left volume x).integrable_comp_of_integrable hg
  have hEq (x : ℝ) : (∫ t : ℝ, g (x+t)) = ∫ t, g t :=
    (measurePreserving_add_left volume x).integral_comp (MeasurableEquiv.addLeft x).measurableEmbedding g
  have Z (x : ℝ) : (∫ t : ℝ, ⟪f x,g (x+t)⟫_ℂ) = ⟪f x,(∫ t, g t)⟫_ℂ := by
    rw [← hEq x]
    exact (innerSL ℂ (f x)).integral_comp_comm (hI x)
  simp_rw [Z]
  exact (innerSLFlip ℂ (∫ t, g t)).integral_comp_commSL (by simp) hf

theorem original_dressed_group_average_inner (D : FramePhaseGroup H) (f g : ℝ → H)
    (hf : Integrable (fun x => D.atFrame (-x) (f x)))
    (hg : Integrable (fun x => D.atFrame (-x) (g x))) :
    (∫ t : ℝ, ∫ x : ℝ, ⟪f x, D.atFrame (-t) (g (x+t))⟫_ℂ) =
      ⟪cutFibre (fun x => D.atFrame (-x) (f x)),
        cutFibre (fun x => D.atFrame (-x) (g x))⟫_ℂ := by
  rw [← original_translation_average_inner _ _ hf hg]
  apply integral_congr_ae
  filter_upwards with t
  apply integral_congr_ae
  filter_upwards with x
  rw [show -(x+t)=-x + -t by ring, D.phase_add,
    LinearIsometryEquiv.inner_map_map]

def physicalFibreTest (ψ : H) (t : ℝ) : H :=
  (Real.exp (-t^2) / Real.sqrt Real.pi) • ψ

theorem original_test_surjects_physical_fibre (ψ : H) :
    Integrable (physicalFibreTest ψ) ∧ Continuous (physicalFibreTest ψ) ∧
    cutFibre (physicalFibreTest ψ)=ψ := by
  have H : Integrable (fun t : ℝ => Real.exp (-t^2)) := by
    simpa using integrable_exp_neg_mul_sq (show (0:ℝ)<1 by norm_num)
  refine ⟨(H.div_const _).smul_const _, by unfold physicalFibreTest; fun_prop,?_⟩
  unfold physicalFibreTest cutFibre
  have H' : (∫ t : ℝ, Real.exp (-t^2)) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1:ℝ)
  rw [integral_smul_const, integral_div, H', div_self (Real.sqrt_pos.2 Real.pi_pos).ne', one_smul]

omit [CompleteSpace H] in
/-- A nonzero physical state on the zero fibre is represented by a
distribution; the same directly correlated point function is not L². -/
theorem original_sharp_constraint_representative_not_l2 (D : FramePhaseGroup H)
    (ψ : H) (hp : ψ ≠ 0) :
    ¬ MemLp (fun x => D.atFrame x ψ) 2 (volume : Measure ℝ) := by
  intro hm
  have H := hm.norm
  have E : (fun x : ℝ => ‖D.atFrame x ψ‖) = fun _ => ‖ψ‖ := by
    funext x
    exact (D.atFrame x).norm_map ψ
  rw [E,memLp_const_iff (by norm_num),Real.volume_univ] at H
  simp [hp] at H

end
end SAQG.Causal.Section10

#print axioms SAQG.Causal.Section10.original_zero_momentum_fibre
#print axioms SAQG.Causal.Section10.original_translation_average_inner
#print axioms SAQG.Causal.Section10.original_dressed_group_average_inner
#print axioms SAQG.Causal.Section10.original_test_surjects_physical_fibre
#print axioms SAQG.Causal.Section10.original_sharp_constraint_representative_not_l2
