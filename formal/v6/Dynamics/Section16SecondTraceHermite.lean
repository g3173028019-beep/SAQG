import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Polynomial

/-! Smooth first-jet interpolation at the set of spectral nodes and
continuous division of a residual that vanishes to first order there.
This preparation for §16 does not choose differentiable eigenbranches,
and a repeated eigenvalue contributes one node, not a false distinctness
hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
open scoped Polynomial Topology
open Polynomial Set Filter
namespace SAQG.Full.Dynamics.Section16SecondTrace

noncomputable def nodeSlopeBasis (s : Finset ℝ) (a : ℝ) : ℝ[X] :=
  (X-C a)*(Lagrange.basis s id a)^2

theorem nodeSlopeBasis_eval (s : Finset ℝ) (a b : ℝ) (hb : b∈s) :
    (nodeSlopeBasis s a).eval b=0 := by
  classical
  by_cases h : a=b
  · subst a
    simp [nodeSlopeBasis]
  · have hB : (Lagrange.basis s id a).eval b=0 := Lagrange.eval_basis_of_ne h hb
    simp [nodeSlopeBasis,hB]

theorem nodeSlopeBasis_derivative_eval (s : Finset ℝ) (a b : ℝ) (hb : b∈s) :
    (nodeSlopeBasis s a).derivative.eval b=if a=b then 1 else 0 := by
  classical
  by_cases h : a=b
  · subst a
    have hB : (Lagrange.basis s id b).eval b=1 :=
      Lagrange.eval_basis_self Function.injective_id.injOn hb
    simp [nodeSlopeBasis,derivative_mul,hB]
  · have hB : (Lagrange.basis s id a).eval b=0 := Lagrange.eval_basis_of_ne h hb
    simp [nodeSlopeBasis,derivative_mul,derivative_sq,h,hB]

theorem exists_polynomial_first_jets (s : Finset ℝ) (f f₁ : ℝ → ℝ) :
    ∃ P : ℝ[X], (∀ a∈s, P.eval a=f a) ∧ (∀ a∈s, P.derivative.eval a=f₁ a) := by
  classical
  let L := Lagrange.interpolate s id f
  let e := fun a => f₁ a-L.derivative.eval a
  let H := ∑ a ∈ s, C (e a)*nodeSlopeBasis s a
  refine ⟨L+H,?_,?_⟩
  · intro a ha
    have hL : L.eval a=f a := Lagrange.eval_interpolate_at_node f Function.injective_id.injOn ha
    simp [H,eval_finsetSum,nodeSlopeBasis_eval,ha,hL]
  · intro a ha
    have hH : H.derivative.eval a=e a := by
      simp only [H,derivative_sum,derivative_C_mul,eval_finsetSum,eval_mul,eval_C]
      simp_rw [fun b => nodeSlopeBasis_derivative_eval s b a ha,mul_ite,mul_one,mul_zero]
      simp [ha]
    rw [derivative_add,eval_add,hH]
    simp [e]

noncomputable def nodePolynomial (s : Finset ℝ) : ℝ[X] :=
  ∏ a ∈ s, (X-C a)

theorem nodePolynomial_eval (s : Finset ℝ) (x : ℝ) :
    (nodePolynomial s).eval x=∏ a∈s, (x-a) := by
  simp [nodePolynomial,eval_prod]

theorem nodePolynomial_eval_zero (s : Finset ℝ) (a : ℝ) (ha : a∈s) :
    (nodePolynomial s).eval a=0 := by
  rw [nodePolynomial_eval]
  exact Finset.prod_eq_zero ha (sub_self a)

/-- Vanishing values and slopes at finitely many nodes imply a genuine
continuous quotient by the monic product over the distinct nodes. -/
theorem residual_first_jets_factor (s : Finset ℝ) (f : ℝ → ℝ)
    (hf : Continuous f) (h₀ : ∀ a∈s, f a=0) (h₁ : ∀ a∈s, HasDerivAt f 0 a) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ a∈s, g a=0) ∧
      ∀ x, f x=(nodePolynomial s).eval x*g x := by
  classical
  let g (x : ℝ) := f x/(nodePolynomial s).eval x
  have hNonzero (x : ℝ) (hx : x∉s) : (nodePolynomial s).eval x≠0 := by
    rw [nodePolynomial_eval]
    exact Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr (fun he => hx (he ▸ ha))
  have hG0 (x : ℝ) (hx : x∈s) : g x=0 := by
    simp [g,nodePolynomial_eval_zero s x hx]
  refine ⟨g,continuous_iff_continuousAt.mpr ?_,hG0,?_⟩
  · intro a
    by_cases ha : a∈s
    · let Q (x : ℝ) := ∏ j∈s.erase a, (x-j)
      have hQ : Continuous Q :=
        continuous_finsetProd _ fun j _ => continuous_id.sub continuous_const
      have hQ0 : Q a≠0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr (Finset.ne_of_mem_erase hj).symm
      have hSlope : Tendsto (fun x => f x/(x-a)) (𝓝[≠] a) (𝓝 0) := by
        apply (h₁ a ha).tendsto_slope.congr'
        filter_upwards with x
        rw [slope_def_field,h₀ a ha,sub_zero]
      have hLim := hSlope.div ((hQ.tendsto a).mono_left nhdsWithin_le_nhds) hQ0
      rw [continuousAt_iff_punctured_nhds,hG0 a ha]
      simp only [zero_div] at hLim
      apply hLim.congr'
      filter_upwards with x
      have hP : (nodePolynomial s).eval x=(x-a)*Q x := by
        rw [nodePolynomial_eval]
        exact (Finset.mul_prod_erase s (fun j => x-j) ha).symm
      change f x/(x-a)/Q x=f x/(nodePolynomial s).eval x
      rw [hP,div_div]
    · exact hf.continuousAt.div (nodePolynomial s).continuous.continuousAt (hNonzero a ha)
  · intro x
    by_cases hx : x∈s
    · simp [h₀ x hx,hG0 x hx]
    · have hP := hNonzero x hx
      unfold g
      field_simp [hP]

#print axioms nodeSlopeBasis_derivative_eval
#print axioms exists_polynomial_first_jets
#print axioms residual_first_jets_factor
end SAQG.Full.Dynamics.Section16SecondTrace
