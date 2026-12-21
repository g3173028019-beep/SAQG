import Quantum.Triplet

/-! The rectangular word is calculated in the Schrödinger representation
of the real mark. Domain issues of the infinitesimal operators Q,P are
not hidden in a Baker--Campbell--Hausdorff truncation: the four operands
are the bounded phase/motion actions on the mark, pointwise on functions.
The eigencomponent label is that of one triplet. -/

namespace SAQG.Quantum

noncomputable def markPhase {ι : Type*} (u : ℝ) (f : ℝ → ι → ℂ) : ℝ → ι → ℂ :=
  fun q i => Complex.exp (Complex.I*(u:ℂ)*(q:ℂ))*f q i

def markShift {ι : Type*} (v : ℝ) (d : ι → ℝ) (f : ℝ → ι → ℂ) : ℝ → ι → ℂ :=
  fun q i => f (q-v*d i) i

theorem rectangular_mark_word {ι : Type*} (u v : ℝ) (d : ι → ℝ) (f : ℝ → ι → ℂ) :
    markPhase u (markShift v d (markPhase (-u) (markShift (-v) d f))) =
      fun q i => Complex.exp (Complex.I*(u:ℂ)*(v:ℂ)*(d i:ℂ))*f q i := by
  funext q i
  simp only [markPhase,markShift]
  have hx : q-v*d i-(-v)*d i = q := by ring
  rw [hx, ← mul_assoc, ← Complex.exp_add]
  push_cast
  congr 2
  ring

theorem rectangular_mass_mark_word (a b m : ℝ) (d : Triplet → ℝ)
    (f : ℝ → Triplet → ℂ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    markPhase (Real.sqrt a/m) (markShift (Real.sqrt b) d
      (markPhase (-(Real.sqrt a/m)) (markShift (-(Real.sqrt b)) d f))) =
      fun q i => Complex.exp (Complex.I*((Real.sqrt (a*b)/m : ℝ):ℂ)*(d i:ℂ))*f q i := by
  rw [rectangular_mark_word]
  funext q i
  congr 2
  rw [Real.sqrt_mul ha]
  push_cast
  ring

end SAQG.Quantum
