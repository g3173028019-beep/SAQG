import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! The finite four-copy reflection of len:seam, before transport
through the rest energy. It has one exactly common channel and
three sum-zero channels; no frequency-dependent mixing parameter. -/
noncomputable section
namespace SAQG.Full.Dynamics

abbrev Quartet := Fin 4 → ℝ

def quartetMean (v : Quartet) : ℝ := (∑ i, v i)/4

def quartetCommon (v : Quartet) : Quartet := fun _ => quartetMean v

def quartetReflection (v : Quartet) : Quartet := fun i => 2*quartetMean v-v i

theorem quartetMean_constant (x : ℝ) :
    quartetMean (fun _ => x) = x := by
  unfold quartetMean
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem quartetReflection_mean (v : Quartet) :
    quartetMean (quartetReflection v) = quartetMean v := by
  unfold quartetMean quartetReflection
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  unfold quartetMean
  ring

theorem quartetReflection_involutive : Function.Involutive quartetReflection := by
  intro v
  funext i
  change 2*quartetMean (quartetReflection v)-(2*quartetMean v-v i) = v i
  rw [quartetReflection_mean]
  ring

theorem quartetReflection_common (x : ℝ) :
    quartetReflection (fun _ => x) = fun _ => x := by
  funext i
  unfold quartetReflection
  rw [quartetMean_constant]
  ring

theorem quartetReflection_sum_zero (v : Quartet) (h : ∑ i, v i = 0) :
    quartetReflection v = -v := by
  funext i
  unfold quartetReflection quartetMean
  rw [h]
  simp

theorem quartet_decomposition (v : Quartet) :
    v = quartetCommon v+(v-quartetCommon v) ∧ (∑ i, (v-quartetCommon v) i) = 0 := by
  constructor
  · abel
  · unfold quartetCommon quartetMean
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring

/-- A concrete three-coordinate description of the negative sector.
The first coordinate is fixed by the sum-zero constraint. -/
def quartetOddCoordinates : (Fin 3 → ℝ) ≃ {v : Quartet // ∑ i, v i = 0} where
  toFun v := ⟨Fin.cons (-(∑ i, v i)) v, by
    rw [Fin.sum_univ_succ]
    simp⟩
  invFun v := Fin.tail v.val
  left_inv v := by funext i; simp [Fin.tail]
  right_inv v := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ ?_ i
    · have h := v.property
      rw [Fin.sum_univ_succ] at h
      change -(∑ i : Fin 3, v.val i.succ) = v.val 0
      linarith
    · intro i
      simp [Fin.tail]

theorem quartetReflection_orthogonal (v u : Quartet) :
    (∑ i, quartetReflection v i*quartetReflection u i) = ∑ i, v i*u i := by
  have h (i : Fin 4) : quartetReflection v i*quartetReflection u i =
      4*quartetMean v*quartetMean u-2*quartetMean v*u i-2*quartetMean u*v i+v i*u i := by
    unfold quartetReflection
    ring
  simp_rw [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum]
  unfold quartetMean
  ring

#print axioms quartetReflection_orthogonal
#print axioms quartetOddCoordinates
end SAQG.Full.Dynamics
