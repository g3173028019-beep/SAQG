import Dynamics.DoubleArmRotatedBasis

/-! The low direction-one modes are normalized in the original finite
spin Hilbert norm. The common normalization is deduced from the actual
transverse symmetric ladder and does not assume a unitary rotation. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1600000

theorem rotated_low_adjacent_norm (N : ℕ) (i : Fin (N+1)) (hi : i.val+1<N) :
    let r : Fin (N+1) := ⟨i.val+1,by omega⟩
    normSq (rotatedMagneticState N i)=normSq (rotatedMagneticState N r) := by
  intro r
  let u := rotatedMagneticState N i
  let v := rotatedMagneticState N r
  let Z := spinThree N
  have hN : 0<N := by omega
  have hrPos : 0 < r.val := by change 0 < i.val+1; omega
  have hrN : r.val<N := hi
  have hSym : Zᵀ=Z := by simp [Z,spinThree]
  have hC : 0<hopping N i.val := hopping_pos (by omega)
  have hRight : u ⬝ᵥ (Z *ᵥ v)=-(hopping N i.val*normSq u) := by
    let L : Fin (N+1) := ⟨r.val-1,by omega⟩
    let S : Fin (N+1) := ⟨r.val+1,by omega⟩
    have hL : L=i := Fin.ext (by change i.val+1-1=i.val; omega)
    have hs : i≠S := by
      intro e
      have e' := congrArg Fin.val e
      change i.val=i.val+1+1 at e'
      omega
    have H := rotatedMagneticState_direction_three_interior N r hrPos hrN
    change Z *ᵥ v = -((hopping N L.val) • rotatedMagneticState N L+
      (hopping N r.val) • rotatedMagneticState N S) at H
    rw [hL] at H
    rw [H,dotProduct_neg,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    have e : u ⬝ᵥ rotatedMagneticState N S=0 := rotatedMagneticState_distinct_orthogonal N i S hs
    rw [e,mul_zero,add_zero]
    rfl
  have hLeft : v ⬝ᵥ (Z *ᵥ u)=-(hopping N i.val*normSq v) := by
    by_cases hz : i.val=0
    · let z : Fin (N+1) := 0
      let w : Fin (N+1) := ⟨1,by omega⟩
      have ez : z=i := Fin.ext (by simpa [z] using hz.symm)
      have ew : w=r := Fin.ext (by change 1=i.val+1; omega)
      have H := rotatedMagneticState_direction_three_zero N hN
      change Z *ᵥ rotatedMagneticState N z =
        -((hopping N 0) • rotatedMagneticState N w) at H
      rw [ez,ew] at H
      change Z *ᵥ u=-((hopping N 0) • v) at H
      rw [H,dotProduct_neg,dotProduct_smul,smul_eq_mul,hz]
      rfl
    · have hi₀ : 0 < i.val := Nat.pos_of_ne_zero hz
      let L : Fin (N+1) := ⟨i.val-1,by omega⟩
      have hl : r≠L := by
        intro h
        have h' := congrArg Fin.val h
        change i.val+1=i.val-1 at h'
        omega
      have H := rotatedMagneticState_direction_three_interior N i hi₀ (by omega)
      change Z *ᵥ u = -((hopping N L.val) • rotatedMagneticState N L+
        (hopping N i.val) • v) at H
      rw [H,dotProduct_neg,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
      have e : v ⬝ᵥ rotatedMagneticState N L=0 := rotatedMagneticState_distinct_orthogonal N r L hl
      rw [e,mul_zero,zero_add]
      rfl
  have H := Matrix.dotProduct_transpose_mulVec Z u v
  rw [hSym,hRight,hLeft] at H
  change normSq u=normSq v
  exact mul_left_cancel₀ hC.ne' (neg_injective H)

theorem rotated_low_norm_is_vacuum_norm (N k : ℕ) (hk : k<N) :
    normSq (rotatedMagneticState N ⟨k,by omega⟩)=normSq (rotatedMagneticState N 0) := by
  induction k with
  | zero =>
    congr 2
  | succ k ih =>
    let i : Fin (N+1) := ⟨k,by omega⟩
    have h := rotated_low_adjacent_norm N i (show i.val+1<N from hk)
    exact h.symm.trans (ih (by omega))

theorem rotated_vacuum_norm_pos (N : ℕ) : 0<normSq (rotatedMagneticState N 0) := by
  let u := rotatedMagneticState N (0:Fin (N+1))
  have hp : 0<u 0 := rotatedMagneticState_at_origin_positive N 0
  change 0<normSq u
  unfold normSq dotProduct
  exact (mul_pos hp hp).trans_le (Finset.single_le_sum
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin (N+1))))=>mul_self_nonneg (u i)) (Finset.mem_univ 0))

def rotatedUnitState (N : ℕ) (i : Fin (N+1)) : State N :=
  (Real.sqrt (normSq (rotatedMagneticState N 0)))⁻¹ • rotatedMagneticState N i

theorem rotatedUnitState_unit_low (N : ℕ) (i : Fin (N+1)) (hi : i.val<N) :
    normSq (rotatedUnitState N i)=1 := by
  have hp := rotated_vacuum_norm_pos N
  have H : normSq (rotatedMagneticState N i)=normSq (rotatedMagneticState N 0) :=
    rotated_low_norm_is_vacuum_norm N i.val hi
  unfold rotatedUnitState
  rw [normSq_scale,inv_pow,Real.sq_sqrt hp.le,H,inv_mul_cancel₀ hp.ne']

#print axioms rotated_low_adjacent_norm
#print axioms rotatedUnitState_unit_low
end SAQG.Full.Dynamics.DoubleArm
