import Gravity.Section27FiniteCoverPoincare

/-! From local controls by restrictions of one nonnegative Dirichlet
energy density to a single global Poincaré inequality. The card factor
is conservative and counts all members of the fixed finite cover. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace SAQG.Full.Gravity.ProductScreen.CoverPoincare

/-- Combine actual finite-cover variance gluing with local restrictions
of the same measured global energy. The geometry, integrability,
sufficiently positive overlaps and local inequalities are supplied
separately; nothing about solvability is an input or conclusion. -/
theorem actual_finite_connected_cover_global_dirichlet {X ι : Type*}
    [MeasurableSpace X] [Fintype ι] (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : 0<μ.real univ) (f energy : X→ℝ)
    (hf : Integrable f μ) (hf₂ : Integrable (fun x=>(f x)^2) μ)
    (he : Integrable energy μ) (ne : ∀ᵐ x ∂μ,0≤energy x)
    (U : ι→Set X) (hU : ∀ i,MeasurableSet (U i)) (cover : ∀ᵐ x ∂μ,∃ i,x∈U i)
    (c : ι→ℝ) (anchor : ι) (N : ℕ) (δ C : ℝ) (hd : 0<δ) (hC : 0≤C)
    (paths : ∀ i,∃ n≤N,∃ p : ℕ→ι,p 0=anchor ∧ p n=i ∧
      ∀ k<n,δ≤μ.real (U (p (k+1))∩U (p k)))
    (localBound : ∀ i,varianceAbout μ (U i) f (c i)≤C*(∫ x in U i,energy x ∂μ)) :
    varianceAbout μ univ f (globalPhysicalMean μ f) ≤
      (2+8*(N:ℝ)^2*(∑ i,μ.real (U i))/δ)*((Fintype.card ι:ℝ)*C)*
        (∫ x,energy x ∂μ) := by
  let k := 2+8*(N:ℝ)^2*(∑ i,μ.real (U i))/δ
  have hk : 0≤k := by unfold k; positivity
  have H := actual_finite_connected_cover_poincare μ hμ f hf hf₂ U hU cover c anchor N δ hd
    paths (fun i=>(∫ x in U i,energy x ∂μ)) (fun _=>C) localBound
  have S : (∑ i,C*(∫ x in U i,energy x ∂μ))≤
      (Fintype.card ι:ℝ)*C*(∫ x,energy x ∂μ) := by
    calc
      _≤ ∑ _i : ι,C*(∫ x,energy x ∂μ) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral he ne) hC
      _=_ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
  calc
    _ ≤ _ := H
    _ ≤ k*((Fintype.card ι:ℝ)*C*(∫ x,energy x ∂μ)) := mul_le_mul_of_nonneg_left S hk
    _ = _ := by unfold k; ring

#print axioms actual_finite_connected_cover_global_dirichlet
end SAQG.Full.Gravity.ProductScreen.CoverPoincare
end
