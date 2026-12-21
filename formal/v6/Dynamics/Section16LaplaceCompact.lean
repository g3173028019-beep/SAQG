import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A compact physical gap law is determined on continuous probes by
its positive integer exponential probes. No premise about infinitely
many independent spectral moments or a density is imposed. -/
namespace SAQG.Full.Dynamics.Section16LaplaceCompact
open MeasureTheory Set Filter Polynomial
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 950000

private theorem compact_probability_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    {d U : ℝ} (hs : ∀ᵐ y ∂μ, y∈Icc d U) {f : ℝ→ℝ} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (hs.mono (fun y hy=>hC y hy))

def expPolynomial (p : ℝ[X]) (y : ℝ) : ℝ := p.eval (Real.exp (-y))*Real.exp (-y)

theorem expPolynomial_continuous (p : ℝ[X]) : Continuous (expPolynomial p) := by
  unfold expPolynomial
  exact (p.continuous.comp (Real.continuous_exp.comp continuous_neg)).mul
    (Real.continuous_exp.comp continuous_neg)

private theorem expPolynomial_integrals (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {d U : ℝ} (hμ : ∀ᵐ y ∂μ, y∈Icc d U) (hν : ∀ᵐ y ∂ν, y∈Icc d U)
    (he : ∀ n : ℕ,
      (∫ y, Real.exp (-((n:ℝ)+1)*y) ∂μ) = ∫ y, Real.exp (-((n:ℝ)+1)*y) ∂ν)
    (p : ℝ[X]) :
    (∫ y, expPolynomial p y ∂μ) = ∫ y, expPolynomial p y ∂ν := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hf : expPolynomial (p+q)=fun y => expPolynomial p y+expPolynomial q y := by
      funext y
      simp only [expPolynomial,Polynomial.eval_add,add_mul]
    rw [hf,integral_add (compact_probability_integrable μ hμ (expPolynomial_continuous p))
      (compact_probability_integrable μ hμ (expPolynomial_continuous q)),
      integral_add (compact_probability_integrable ν hν (expPolynomial_continuous p))
      (compact_probability_integrable ν hν (expPolynomial_continuous q)),hp,hq]
  | monomial n c =>
    have hf : expPolynomial (monomial n c)=fun y => c*Real.exp (-((n:ℝ)+1)*y) := by
      funext y
      rw [expPolynomial,Polynomial.eval_monomial,mul_assoc,← Real.exp_natCast_mul,← Real.exp_add]
      congr 2
      ring
    rw [hf,integral_const_mul,integral_const_mul,he n]

theorem continuous_probes_of_positive_laplace (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {d U : ℝ} (hd : 0≤d)
    (hμ : ∀ᵐ y ∂μ, y∈Icc d U) (hν : ∀ᵐ y ∂ν, y∈Icc d U)
    (he : ∀ n : ℕ,
      (∫ y, Real.exp (-((n:ℝ)+1)*y) ∂μ) = ∫ y, Real.exp (-((n:ℝ)+1)*y) ∂ν)
    (f : ℝ→ℝ) (hf : Continuous f) :
    (∫ y, f y ∂μ)=∫ y, f y ∂ν := by
  let A := μ.real univ+ν.real univ
  let D := |(∫ y, f y ∂μ)-(∫ y, f y ∂ν)|
  by_contra hne
  have hD : 0<D := abs_pos.2 (sub_ne_zero.mpr hne)
  have hA : 0≤A := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  let ε := D/(2*(A+1))
  have hε : 0<ε := div_pos hD (by positivity)
  let g : ℝ→ℝ := fun v => f (-Real.log v)/v
  have hg : ContinuousOn g (Icc (Real.exp (-U)) (Real.exp (-d))) := by
    have hz (v : ℝ) (hv : v∈Icc (Real.exp (-U)) (Real.exp (-d))) : v≠0 :=
      ((Real.exp_pos _).trans_le hv.1).ne'
    apply (hf.comp_continuousOn ((Real.continuousOn_log.mono
      (fun v hv=>show v∈({0}:Set ℝ)ᶜ from hz v hv)).neg)).div continuousOn_id hz
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn _ _ g hg ε hε
  have hh (y : ℝ) (hy : y∈Icc d U) : ‖f y-expPolynomial p y‖≤ε := by
    let v := Real.exp (-y)
    have hv : v∈Icc (Real.exp (-U)) (Real.exp (-d)) :=
      ⟨Real.exp_le_exp.2 (neg_le_neg hy.2),Real.exp_le_exp.2 (neg_le_neg hy.1)⟩
    have hvp : 0<v := Real.exp_pos _
    have hv1 : v≤1 := (Real.exp_le_one_iff).2 (by linarith [hy.1])
    have hgv : g v * v=f y := by
      unfold g v
      rw [Real.log_exp,neg_neg,div_mul_cancel₀ _ hvp.ne']
    have hb : (f y-expPolynomial p y)=(g v-p.eval v)*v := by
      rw [sub_mul,hgv]
      rfl
    rw [hb,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hvp.le,abs_sub_comm]
    exact (mul_le_mul_of_nonneg_right (hp v hv).le hvp.le).trans
      (by simpa using mul_le_mul_of_nonneg_left hv1 hε.le)
  have h₁ := norm_integral_le_of_norm_le_const (μ:=μ) (hμ.mono hh)
  have h₂ := norm_integral_le_of_norm_le_const (μ:=ν) (hν.mono hh)
  rw [integral_sub (compact_probability_integrable μ hμ hf)
    (compact_probability_integrable μ hμ (expPolynomial_continuous p)),Real.norm_eq_abs] at h₁
  rw [integral_sub (compact_probability_integrable ν hν hf)
    (compact_probability_integrable ν hν (expPolynomial_continuous p)),Real.norm_eq_abs] at h₂
  rw [expPolynomial_integrals μ ν hμ hν he p] at h₁
  have hTri : D≤ε*A := by
    dsimp [D,A]
    calc
      _ ≤ |(∫ y, f y ∂μ)-(∫ y, expPolynomial p y ∂ν)| +
          |(∫ y, f y ∂ν)-(∫ y, expPolynomial p y ∂ν)| := by
        rw [abs_sub_comm (∫ y, f y ∂ν) (∫ y, expPolynomial p y ∂ν)]
        exact abs_sub_le _ _ _
      _ ≤ _ := by rw [mul_add]; exact add_le_add h₁ h₂
  have hTiny : ε*A<D := by
    unfold ε
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (show 0<2*(A+1) by positivity)).2
    nlinarith [mul_nonneg hD.le hA]
  exact (not_lt_of_ge hTri) hTiny

#print axioms continuous_probes_of_positive_laplace
end
end SAQG.Full.Dynamics.Section16LaplaceCompact
