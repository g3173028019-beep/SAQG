import Quantum.Mass
import Quantum.Junction
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators
open Matrix
namespace SAQG.Quantum

variable {ι : Type*} [Fintype ι]

/-- Real orthonormal spectral frame of a measured, finite, positive
first-order support. The column belongs to the same support as the load. -/
structure SpectralPort (ι : Type*) [Fintype ι] where
  mass : ι → ℝ
  column : ι → ℝ
  positive : ∀ i, 0 < mass i
  unit : ∑ i, (column i)^2 = 1

noncomputable def SpectralPort.p (s : SpectralPort ι) (i : ι) : ℝ := s.column i ^ 2

theorem SpectralPort.p_nonneg (s : SpectralPort ι) (i : ι) : 0 ≤ s.p i := sq_nonneg _
theorem SpectralPort.p_unit (s : SpectralPort ι) : ∑ i, s.p i = 1 := s.unit

noncomputable def SpectralPort.alpha (s : SpectralPort ι) (lambda : ℝ) : ℝ :=
  ∑ i, s.p i*s.mass i/(lambda+s.mass i^2)

noncomputable def SpectralPort.beta (s : SpectralPort ι) (lambda : ℝ) : ℝ :=
  ∑ i, s.p i/(lambda+s.mass i^2)

noncomputable def SpectralPort.T (s : SpectralPort ι) (lambda : ℝ) : ℝ :=
  (s.alpha lambda)^2+lambda*(s.beta lambda)^2

theorem reciprocal_shift (h k : ℝ) (hn : h^2+k^2 ≠ 0) :
    ((h : ℂ)+Complex.I*(k : ℂ))⁻¹ =
      (((h/(h^2+k^2) : ℝ) : ℂ) - Complex.I*((k/(h^2+k^2) : ℝ) : ℂ)) := by
  have hd : (((h^2+k^2 : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hn
  apply inv_eq_of_mul_eq_one_left
  push_cast
  have hc : (h:ℂ)^2 + (k:ℂ)^2 ≠ 0 := by exact_mod_cast hn
  field_simp [hc]
  linear_combination -(k^2 : ℂ) * Complex.I_sq

private theorem sum_frequency_component (s : SpectralPort ι) (k : ℝ) :
    returnPlus (fun i => (s.mass i : ℂ)) (fun i => (s.column i : ℂ))
      (Complex.I*(k : ℂ)) =
    (s.alpha (k^2) : ℂ) - Complex.I * (k : ℂ) * (s.beta (k^2) : ℂ) := by
  rw [returnPlus, SpectralPort.alpha, SpectralPort.beta]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hn : s.mass i ^ 2 + k^2 ≠ 0 := by have := s.positive i; positivity
  rw [div_eq_mul_inv, reciprocal_shift _ _ hn]
  simp only [SpectralPort.p, Complex.ofReal_pow]
  push_cast
  rw [add_comm ((k:ℂ)^2) ((s.mass i:ℂ)^2)]
  ring

theorem finite_support_physical_det [DecidableEq ι] (s : SpectralPort ι) (X A B k : ℝ) :
    (massAt (fun i => (s.mass i : ℂ)) (fun i => (s.column i : ℂ))
       (X : ℂ) (A : ℂ) (B : ℂ) 0 ^ 2 + ((k^2 : ℝ) : ℂ) • 1).det =
      (freeAt (fun i => (s.mass i : ℂ)) 0 ^ 2 + ((k^2 : ℝ) : ℂ) • 1).det *
      ((1 + signedNormSq X A B * s.T (k^2) : ℝ) : ℂ)^8 := by
  let h : ι → ℂ := fun i => (s.mass i : ℂ)
  let e : ι → ℂ := fun i => (s.column i : ℂ)
  let z : ℂ := Complex.I*(k : ℂ)
  have hn (i : ι) (c : Copy) : h i * grading c + z ≠ 0 := by
    intro hzero
    have hr := congrArg Complex.re hzero
    have hp := (s.positive i).ne'
    apply hp
    cases c <;> simpa [h,z,grading] using hr
  have hm (i : ι) (c : Copy) : h i * grading c + (-z) ≠ 0 := by
    intro hzero
    have hr := congrArg Complex.re hzero
    have hp := (s.positive i).ne'
    apply hp
    cases c <;> simpa [h,z,grading] using hr
  have hz2 : -(z^2) = ((k^2 : ℝ) : ℂ) := by
    dsimp [z]; push_cast; rw [mul_pow, Complex.I_sq]; ring
  have hp : returnPlus h e z = (s.alpha (k^2) : ℂ) -
      Complex.I * (k : ℂ) * (s.beta (k^2) : ℂ) := sum_frequency_component s k
  have hm' : returnMinus h e z = -((s.alpha (k^2) : ℂ) +
      Complex.I * (k : ℂ) * (s.beta (k^2) : ℂ)) := by
    have hu : returnMinus h e z = -(returnPlus h e (Complex.I*((-k : ℝ) : ℂ))) := by
      rw [returnMinus, returnPlus, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [show -h i+z = -(h i+Complex.I*((-k : ℝ) : ℂ)) by push_cast; dsimp [z]; ring, div_neg]
    rw [hu]
    change -returnPlus (fun i => (s.mass i : ℂ)) (fun i => (s.column i : ℂ))
      (Complex.I*((-k : ℝ) : ℂ)) = _
    rw [sum_frequency_component s (-k), neg_sq]
    push_cast
    ring
  have hdet := finite_support_det_square h e (X:ℂ) (A:ℂ) (B:ℂ) z hn hm
  rw [sub_eq_add_neg, ← neg_smul, sub_eq_add_neg, ← neg_smul, hz2, hp, hm'] at hdet
  change (massAt h e (X:ℂ) (A:ℂ) (B:ℂ) 0 ^ 2 + ((k^2 : ℝ) : ℂ) • 1).det = _
  rw [hdet]
  congr 2
  unfold signedNormSq SpectralPort.T
  push_cast
  linear_combination -((k:ℂ)^2*(s.beta (k^2):ℂ)^2 *
    ((X:ℂ)^2+(A:ℂ)^2+(B:ℂ)^2)) * Complex.I_sq

theorem two_positive_resolvents (m n l : ℝ)
    (hm : 0 < m) (hn : 0 < n) (hl : 0 ≤ l) :
    (l+m*n)/((l+m^2)*(l+n^2)) =
      m/(m+n)/(l+m^2)+n/(m+n)/(l+n^2) := by
  have h1 : 0 < l+m^2 := by positivity
  have h2 : 0 < l+n^2 := by positivity
  field_simp [h1.ne', h2.ne', (add_pos hm hn).ne']
  ring

noncomputable def SpectralPort.w (s : SpectralPort ι) (i : ι) : ℝ :=
  2*s.p i*∑ j, s.p j*s.mass i/(s.mass i+s.mass j)

theorem SpectralPort.w_nonneg (s : SpectralPort ι) (i : ι) : 0 ≤ s.w i := by
  apply mul_nonneg (mul_nonneg (by norm_num) (s.p_nonneg i))
  apply Finset.sum_nonneg
  intro j _
  exact div_nonneg (mul_nonneg (s.p_nonneg j) (s.positive i).le)
    (add_pos (s.positive i) (s.positive j)).le

theorem SpectralPort.w_unit (s : SpectralPort ι) : ∑ i, s.w i = 1 := by
  unfold w
  simp_rw [Finset.mul_sum]
  let f := fun i j => s.p i*s.p j*s.mass i/(s.mass i+s.mass j)
  have hf : ∀ i j, 2*s.p i*(s.p j*s.mass i/(s.mass i+s.mass j)) = (2:ℝ)*f i j := by
    intros; dsimp [f]; ring
  simp_rw [hf, ← Finset.mul_sum]
  let D := ∑ i, ∑ j, f i j
  change 2*D = 1
  rw [two_mul]
  change (∑ i, ∑ j, f i j)+(∑ i, ∑ j, f i j) = 1
  nth_rewrite 2 [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  have h : ∀ i j, f i j+f j i = s.p i*s.p j := by
    intro i j
    dsimp [f]
    rw [add_comm (s.mass j) (s.mass i)]
    field_simp [(add_pos (s.positive i) (s.positive j)).ne']
  simp_rw [h, ← Finset.mul_sum, s.p_unit, mul_one]
  exact s.p_unit

theorem SpectralPort.exact_positive_decomposition (s : SpectralPort ι) (l : ℝ) (hl : 0 ≤ l) :
    s.T l = ∑ i, s.w i/(l+s.mass i^2) := by
  unfold T alpha beta w
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  let f := fun i j => s.p i*s.p j*(s.mass i/(s.mass i+s.mass j)/(l+s.mass i^2))
  have he : ∀ i j,
      s.p i*s.mass i/(l+s.mass i*s.mass i)*(s.p j*s.mass j/(l+s.mass j*s.mass j)) +
        l*(s.p i/(l+s.mass i*s.mass i)*(s.p j/(l+s.mass j*s.mass j))) = f i j+f j i := by
    intro i j
    dsimp [f]
    simp_rw [← pow_two]
    have h1 : 0 < l+s.mass i^2 := by have := s.positive i; positivity
    have h2 : 0 < l+s.mass j^2 := by have := s.positive j; positivity
    rw [show s.p i*s.mass i/(l+s.mass i^2)*(s.p j*s.mass j/(l+s.mass j^2)) +
        l*(s.p i/(l+s.mass i^2)*(s.p j/(l+s.mass j^2))) =
        s.p i*s.p j*((l+s.mass i*s.mass j)/((l+s.mass i^2)*(l+s.mass j^2))) by
          field_simp [h1.ne', h2.ne']; ring]
    rw [two_positive_resolvents _ _ _ (s.positive i) (s.positive j) hl,
      add_comm (s.mass j) (s.mass i)]
    ring
  simp_rw [he, Finset.sum_add_distrib]
  nth_rewrite 2 [Finset.sum_comm]
  simp_rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  -- the two orientations of each encounter give the same total after swapping labels
  apply Finset.sum_congr rfl
  intro j _
  dsimp [f]
  ring

end SAQG.Quantum
