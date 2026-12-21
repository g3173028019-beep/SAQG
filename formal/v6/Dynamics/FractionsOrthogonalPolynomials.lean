import Dynamics.FractionsJacobiMeasure
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Roots

/-! A measured, atomless residual admits actual higher orthogonal
polynomials. The monic polynomial of each order is constructed by
a real Hankel normal equation from its measured moments, without
postulating an invertible moment matrix. -/
namespace SAQG.Full.Dynamics.Fractions
open Set Filter MeasureTheory Matrix Polynomial
open scoped BigOperators Polynomial
noncomputable section
set_option maxHeartbeats 1500000

private theorem compact_real_continuous_integrable
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : ∀ᵐ t ∂μ,t∈Icc (0:ℝ) 1)
    (f : ℝ→ℝ) (hf : Continuous f) : Integrable f μ := by
  have h := hf.continuousOn.integrableOn_compact (μ:=μ) (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  unfold IntegrableOn at h
  rwa [Measure.restrict_eq_self_of_ae_mem hs] at h

theorem atomless_polynomial_square_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (support : ∀ᵐ t ∂μ,t∈Icc (0:ℝ) 1)
    (p : ℝ[X]) (hp : p≠0) : 0<∫ t,(p.eval t)^2 ∂μ := by
  classical
  have hI := compact_real_continuous_integrable μ support _ (p.continuous.pow 2)
  have hR : ∀ᵐ t ∂μ,p.eval t≠0 := by
    have ht : ∀ᵐ t ∂μ,∀ a∈p.roots.toFinset,t≠a :=
      (Filter.eventually_all_finset _).2 (fun a _ => Measure.ae_ne μ a)
    filter_upwards [ht] with t ht
    intro h
    have hm : t∈p.roots := (Polynomial.mem_roots hp).2 h
    exact ht t (Multiset.mem_toFinset.mpr hm) rfl
  have hn : 0 ≤ᵐ[μ] (fun t => (p.eval t)^2) :=
    Filter.Eventually.of_forall (fun t => sq_nonneg _)
  have hNN := integral_nonneg_of_ae hn
  by_contra hc
  have he : (∫ t,(p.eval t)^2 ∂μ)=0 := le_antisymm (le_of_not_gt hc) hNN
  have hBad := (integral_eq_zero_iff_of_nonneg_ae hn hI).mp he
  have hAlways : ∀ᵐ _ : ℝ ∂μ,False := by
    filter_upwards [hR,hBad] with t hr hz
    apply hr
    by_contra hh
    have hsq := mul_self_pos.mpr hh
    rw [←pow_two,hz] at hsq
    exact (lt_irrefl _ hsq)
  have hNe : NeBot (ae μ) := inferInstance
  exact hNe.ne (Filter.eventually_false_iff_eq_bot.mp hAlways)

def momentHankel (μ : Measure ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => transformedMoment μ (i.val+j.val)

def coordinatePolynomial {n : ℕ} (u : Fin n→ℝ) : ℝ[X] :=
  ∑ i : Fin n,Polynomial.C (u i)*Polynomial.X^i.val

theorem coordinatePolynomial_coeff {n : ℕ} (u : Fin n→ℝ) (i : Fin n) :
    (coordinatePolynomial u).coeff i.val=u i := by
  classical
  unfold coordinatePolynomial
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hn : i.val≠j.val := fun e => hj (Fin.ext e.symm)
    simp [hn]
  · simp

theorem coordinatePolynomial_nonzero {n : ℕ} (u : Fin n→ℝ) (h : u≠0) :
    coordinatePolynomial u≠0 := by
  intro hp
  apply h
  funext i
  rw [←coordinatePolynomial_coeff u i,hp]
  simp

theorem momentHankel_real_posDef (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (support : ∀ᵐ t ∂μ,t∈Icc (0:ℝ) 1) (n : ℕ) :
    (momentHankel μ n).PosDef := by
  classical
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.transpose_apply,momentHankel]
    rw [Nat.add_comm]
  · intro u hu
    have hF (i j : Fin n) : Integrable (fun t : ℝ => (u i*u j)*t^(i.val+j.val)) μ :=
      compact_real_continuous_integrable μ support _ (continuous_const.mul (continuous_id.pow _))
    have hE (t : ℝ) : (coordinatePolynomial u).eval t^2=
          ∑ i : Fin n,∑ j : Fin n,(u i*u j)*t^(i.val+j.val) := by
      unfold coordinatePolynomial
      simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
        Polynomial.eval_X,pow_two]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
      ring
    have hQ : (∫ t,(coordinatePolynomial u).eval t^2 ∂μ)=dotProduct u (momentHankel μ n *ᵥ u) := by
      simp_rw [hE,integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hF i j)),
        integral_finsetSum _ (fun j _ => hF _ j),integral_const_mul]
      simp only [Matrix.mulVec,dotProduct,momentHankel,transformedMoment,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    have h := atomless_polynomial_square_pos μ support (coordinatePolynomial u) (coordinatePolynomial_nonzero u hu)
    rw [hQ] at h
    simpa only [Pi.star_apply,star_trivial] using h

def momentHankel_rhs (μ : Measure ℝ) (n : ℕ) : Fin n→ℝ :=
  fun i => transformedMoment μ (n+i.val)

/-- This is (t^n) with its true L² projection to smaller monomials
subtracted. No recurrence coefficients are chosen or fitted. -/
def measuredMonicOrthogonal (μ : Measure ℝ) (n : ℕ) : ℝ[X] :=
  Polynomial.X^n-coordinatePolynomial ((momentHankel μ n)⁻¹ *ᵥ momentHankel_rhs μ n)

theorem measuredMonicOrthogonal_determined_degree (μ : Measure ℝ) (n : ℕ) :
    (measuredMonicOrthogonal μ n).coeff n=1 ∧
      ∀ m>n,(measuredMonicOrthogonal μ n).coeff m=0 := by
  classical
  have h (m : ℕ) (hm : n≤m) :
      (coordinatePolynomial ((momentHankel μ n)⁻¹ *ᵥ momentHankel_rhs μ n)).coeff m=0 := by
    unfold coordinatePolynomial
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    have hn : m≠i.val := by have := i.isLt; omega
    rw [Polynomial.coeff_C_mul_X_pow,ite_eq_right hn]
  unfold measuredMonicOrthogonal
  constructor
  · rw [Polynomial.coeff_sub,Polynomial.coeff_X_pow_self,h _ le_rfl,sub_zero]
  · intro m hm
    rw [Polynomial.coeff_sub,Polynomial.coeff_X_pow,ite_eq_right hm.ne',h _ hm.le,sub_zero]

theorem measuredMonicOrthogonal_kills_lower_monomials (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (support : ∀ᵐ t ∂μ,t∈Icc (0:ℝ) 1) (n : ℕ) (j : Fin n) :
    (∫ t,(measuredMonicOrthogonal μ n).eval t*t^j.val ∂μ)=0 := by
  classical
  let H := momentHankel μ n
  let b := momentHankel_rhs μ n
  let u := H⁻¹ *ᵥ b
  have hH : IsUnit H.det := isUnit_iff_ne_zero.mpr (momentHankel_real_posDef μ support n).det_pos.ne'
  have hsolve : H *ᵥ u=b := by
    unfold u
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hH,Matrix.one_mulVec]
  have hE (t : ℝ) : (measuredMonicOrthogonal μ n).eval t*t^j.val=
      t^(n+j.val)-∑ i : Fin n,u i*t^(j.val+i.val) := by
    change (Polynomial.X^n-coordinatePolynomial u).eval t*t^j.val=_
    unfold coordinatePolynomial
    simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_finsetSum,
      Polynomial.eval_mul,Polynomial.eval_C,sub_mul,Finset.sum_mul]
    rw [←pow_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
    ring
  have hs (i : Fin n) : Integrable (fun t : ℝ => u i*t^(j.val+i.val)) μ :=
    compact_real_continuous_integrable μ support _ (continuous_const.mul (continuous_id.pow _))
  have hb : Integrable (fun t : ℝ => t^(n+j.val)) μ :=
    compact_real_continuous_integrable μ support _ (continuous_id.pow _)
  simp_rw [hE,integral_sub hb (integrable_finsetSum _ (fun i _ => hs i)),
    integral_finsetSum _ (fun i _ => hs i),integral_const_mul]
  have he := congrFun hsolve j
  change (∑ i : Fin n,transformedMoment μ (j.val+i.val)*u i)=transformedMoment μ (n+j.val) at he
  simp_rw [mul_comm (u _)]
  exact sub_eq_zero.mpr he.symm

#print axioms atomless_polynomial_square_pos
#print axioms coordinatePolynomial_coeff
#print axioms momentHankel_real_posDef
#print axioms measuredMonicOrthogonal_determined_degree
#print axioms measuredMonicOrthogonal_kills_lower_monomials
#print axioms coordinatePolynomial_nonzero
end
end SAQG.Full.Dynamics.Fractions
