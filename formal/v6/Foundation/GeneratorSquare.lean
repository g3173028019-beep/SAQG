import Foundation.PlanarResolvent

/-! Domain-level identification of the shifted energy graph as the
actual square of the full angular-fibre multiplication generator. -/
set_option autoImplicit false
namespace SAQG.Foundation.GeneratorSquare
open MeasureTheory Filter Set
open scoped ENNReal
open AreaHilbert LogPolar PlanarFourier PlanarResolvent MultiplierOperator PhysicalContactSpectrum

theorem multiplication_square_graph {X : Type} [MeasurableSpace X] {μ : Measure X}
    (m : X → ℝ) (hm : Measurable m) (f g : L2C μ) :
    (f,g) ∈ graph (fun x => (((m x)^2 : ℝ) : ℂ)) ↔
      ∃ h : L2C μ, (f,h) ∈ graph (fun x => (m x : ℂ)) ∧
        (h,g) ∈ graph (fun x => (m x : ℂ)) := by
  change (∀ᵐ x ∂μ, g x = (((m x)^2 : ℝ) : ℂ)*f x) ↔ _
  constructor
  · intro hG
    have hM : MemLp (fun x => (m x : ℂ)*f x) 2 μ := by
      apply ((Lp.memLp f).norm.add (Lp.memLp g).norm).mono'
        ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      filter_upwards [hG] with x hx
      change ‖(m x : ℂ)*f x‖ ≤ ‖f x‖ + ‖g x‖
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hx,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)]
      calc
        _ ≤ (1+(m x)^2)*‖f x‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          rw [← sq_abs]
          nlinarith [sq_nonneg (|m x| - 1/2)]
        _ = _ := by ring
    refine ⟨hM.toLp _,hM.coeFn_toLp,?_⟩
    change ∀ᵐ x ∂μ, g x = (m x : ℂ)*hM.toLp _ x
    filter_upwards [hG,hM.coeFn_toLp] with x hx hy
    rw [hy,hx,Complex.ofReal_pow,pow_two,mul_assoc]
  · rintro ⟨h,hA,hB⟩
    change ∀ᵐ x ∂μ, h x = (m x : ℂ)*f x at hA
    change ∀ᵐ x ∂μ, g x = (m x : ℂ)*h x at hB
    filter_upwards [hA,hB] with x hx hy
    rw [hy,hx,Complex.ofReal_pow,pow_two,mul_assoc]

theorem planar_dilation_square_graph (f g : PlanarL2) :
    (f,g) ∈ planarGraph (fun p => (((scale*p.1)^2 : ℝ) : ℂ)) ↔
      ∃ h : PlanarL2, (f,h) ∈ planarDilationGraph ∧ (h,g) ∈ planarDilationGraph := by
  have hm : Measurable (fun p : ℝ×ℝ => -scale*p.1) := measurable_const.mul measurable_fst
  have he (p : ℝ×ℝ) : (-scale*p.1)^2 = (scale*p.1)^2 := by ring
  have h := multiplication_square_graph _ hm (planeFourier f) (planeFourier g)
  simp_rw [he] at h
  constructor
  · intro hf
    obtain ⟨s,h₁,h₂⟩ := h.1 hf
    refine ⟨planeFourier.symm s,?_,?_⟩
    · change (planeFourier f,planeFourier (planeFourier.symm s)) ∈ graph _
      rw [planeFourier.apply_symm_apply]
      exact h₁
    · change (planeFourier (planeFourier.symm s),planeFourier g) ∈ graph _
      rw [planeFourier.apply_symm_apply]
      exact h₂
  · rintro ⟨s,h₁,h₂⟩
    exact h.2 ⟨planeFourier s,h₁,h₂⟩

end SAQG.Foundation.GeneratorSquare
