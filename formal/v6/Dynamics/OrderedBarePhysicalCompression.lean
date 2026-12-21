import Dynamics.OrderedBareCliffordBridge
import Quantum.Response

/-! The free resolvent of the actual visible first-order mass list,
with the measured original (not refitted dressed) column. -/
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1300000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def bareOriginalInjection (S : SpectralPort ι) : Matrix (ι × Fin 2) (Fin 2) ℂ :=
  fun j k => if j.2=k then Complex.ofReal (S.column j.1) else 0

def bareSignedMassEntry (S : SpectralPort ι) (k : ℝ) (q : ι × Fin 2) : ℂ :=
  Complex.ofReal (if q.2=0 then S.mass q.1 else -S.mass q.1) - Complex.I*Complex.ofReal k

def bareFreeOriginalResolvent (S : SpectralPort ι) (k : ℝ) : Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  Matrix.diagonal (fun q => (bareSignedMassEntry S k q)⁻¹)

theorem bare_free_original_inverts (S : SpectralPort ι) (k : ℝ) :
    bareFreeOriginalResolvent S k * Matrix.diagonal (bareSignedMassEntry S k) = 1 := by
  rw [bareFreeOriginalResolvent,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
  congr 1
  funext q
  have hn : bareSignedMassEntry S k q ≠ 0 := by
    intro h
    have hz := congrArg Complex.re h
    have hp := S.positive q.1
    by_cases hq : q.2=0 <;> simp [bareSignedMassEntry,hq,Complex.sub_re,Complex.mul_re] at hz <;> linarith
  exact inv_mul_cancel₀ hn

private theorem signed_mass_reciprocal (a k : ℝ) (ha : a≠0) :
    ((a:ℂ)-Complex.I*(k:ℂ))⁻¹ =
      Complex.ofReal (a/(a^2+k^2)) + Complex.I*Complex.ofReal (k/(a^2+k^2)) := by
  have hn : a^2+(-k)^2 ≠ 0 := (by positivity : 0<a^2+(-k)^2).ne'
  simpa [sub_eq_add_neg,neg_div,mul_neg,neg_neg] using reciprocal_shift a (-k) hn

private theorem original_entry_sum (S : SpectralPort ι) (k : ℝ) (sgn : ℝ) (hs : sgn=1 ∨ sgn= -1) :
    (∑ j, Complex.ofReal (S.column j)*
        ((Complex.ofReal (sgn*S.mass j)-Complex.I*Complex.ofReal k)⁻¹*
          Complex.ofReal (S.column j))) =
      Complex.ofReal (sgn*S.alpha (k^2))+
        Complex.I*Complex.ofReal (k*S.beta (k^2)) := by
  have hs₀ : sgn≠0 := by rcases hs with rfl|rfl <;> norm_num
  have hs₂ : sgn^2=1 := by rcases hs with rfl|rfl <;> norm_num
  simp_rw [signed_mass_reciprocal _ k (mul_ne_zero hs₀ (S.positive _).ne')]
  simp_rw [mul_pow,hs₂,one_mul]
  unfold SpectralPort.alpha SpectralPort.beta SpectralPort.p
  push_cast
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (Complex.ofReal (S.mass j))^2+(Complex.ofReal k)^2=
    (Complex.ofReal k)^2+(Complex.ofReal (S.mass j))^2 by ring]
  ring

theorem bare_original_free_compression (S : SpectralPort ι) (k : ℝ) :
    (bareOriginalInjection S)ᵀ * bareFreeOriginalResolvent S k * bareOriginalInjection S =
      twoPortFree (S.alpha (k^2)) (S.beta (k^2)) k := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [bareFreeOriginalResolvent,Matrix.mul_diagonal,Matrix.transpose_apply]
  rw [Fintype.sum_prod_type]
  fin_cases i <;> fin_cases j
  · simpa [bareOriginalInjection,bareSignedMassEntry,Fin.sum_univ_two,twoPortFree,mul_assoc] using
      original_entry_sum S k 1 (Or.inl rfl)
  · simp [bareOriginalInjection,Fin.sum_univ_two,twoPortFree]
  · simp [bareOriginalInjection,Fin.sum_univ_two,twoPortFree]
  · simpa [bareOriginalInjection,bareSignedMassEntry,Fin.sum_univ_two,twoPortFree,mul_assoc] using
      original_entry_sum S k (-1) (Or.inr rfl)

#print axioms bare_free_original_inverts
#print axioms bare_original_free_compression
end
end SAQG.Full.Dynamics
