import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! §5.1: the actual two-creation rest algebra and its little-group
carrier. The basis is vacuum, mode 0, mode 1, then the ordered pair.
The spectator spinor is the second index in the middle occupancy. -/
namespace SAQG.Quantum.Section05
open Matrix
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1800000

abbrev RestFockMatrix := Matrix (Fin 4) (Fin 4) ℂ
abbrev SpinMatrix := Matrix (Fin 2) (Fin 2) ℂ

def restCreate0 : RestFockMatrix := !![0,0,0,0;1,0,0,0;0,0,0,0;0,0,1,0]
def restCreate1 : RestFockMatrix := !![0,0,0,0;0,0,0,0;1,0,0,0;0,-1,0,0]

def restCreate (i : Fin 2) : RestFockMatrix :=
  if i=0 then restCreate0 else restCreate1

def restAnnihilate (i : Fin 2) : RestFockMatrix := (restCreate i)ᴴ

theorem actual_rest_fock_CAR (i j : Fin 2) :
    restAnnihilate i*restCreate j+restCreate j*restAnnihilate i=
      (if i=j then (1:RestFockMatrix) else 0) ∧
    restCreate i*restCreate j+restCreate j*restCreate i=0 ∧
    restAnnihilate i*restAnnihilate j+restAnnihilate j*restAnnihilate i=0 := by
  refine ⟨?_,?_,?_⟩ <;> fin_cases i <;> fin_cases j <;> ext k l <;> fin_cases k <;> fin_cases l <;>
    norm_num [restAnnihilate,restCreate,restCreate0,restCreate1,Matrix.mul_apply,Matrix.vecMul,
      dotProduct,Matrix.conjTranspose_apply,Fin.sum_univ_four]

def phasedCreation (v : Fin 2→ℂ) : RestFockMatrix :=
  (v 0) • restCreate0+(v 1) • restCreate1

/-- The Fock lift uses the two exterior powers, not a label attached to
an unrelated four-dimensional carrier. -/
def littleGroupFock (U : SpinMatrix) : RestFockMatrix :=
  !![1,0,0,0;0,U 0 0,U 0 1,0;0,U 1 0,U 1 1,0;0,0,0,U.det]

theorem actual_exterior_Fock_creation_covariance (U : SpinMatrix) (v : Fin 2→ℂ) :
    littleGroupFock U*phasedCreation v=
      phasedCreation (U *ᵥ v)*littleGroupFock U := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [littleGroupFock,phasedCreation,restCreate0,restCreate1,Matrix.mul_apply,Matrix.mulVec,
      dotProduct,Fin.sum_univ_two,Fin.sum_univ_four,Matrix.det_fin_two] <;> ring

theorem actual_rest_little_group_multiplication (U V : SpinMatrix) :
    littleGroupFock (U*V)=littleGroupFock U*littleGroupFock V := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [littleGroupFock,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_four,Matrix.det_mul]

/-- On the fermionic 0- and 2-occupancies the one remaining spinor
index carries U; on middle occupancy the two indices both carry U.
The determinant-one premise is precisely the SU(2) little group action
on the top exterior power, not a dynamical assumption on the junction. -/
theorem actual_rest_occupancy_action (U : SpinMatrix) (hU : U.det=1) (v : Fin 2→ℂ) :
    littleGroupFock U *ᵥ ![1,0,0,0]=![1,0,0,0] ∧
    littleGroupFock U *ᵥ ![0,v 0,v 1,0]=![0,(U *ᵥ v) 0,(U *ᵥ v) 1,0] ∧
    littleGroupFock U *ᵥ ![0,0,0,1]=![0,0,0,1] := by
  constructor
  · funext i
    fin_cases i <;> norm_num [littleGroupFock,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  constructor
  · funext i
    fin_cases i <;> norm_num [littleGroupFock,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Fin.sum_univ_four]
  · funext i
    fin_cases i <;> norm_num [littleGroupFock,Matrix.mulVec,dotProduct,Fin.sum_univ_four,hU]

def spinPairAction (U X : SpinMatrix) : SpinMatrix := U*X*Uᵀ

def spinFermionicCross (X : SpinMatrix) : SpinMatrix := -Xᵀ
def spinSinglet (c : ℂ) : SpinMatrix := !![0,c;-c,0]
def spinTriplet (a b c : ℂ) : SpinMatrix := !![a,b;b,c]

theorem actual_pair_crossing_intertwines_little_group (U X : SpinMatrix) :
    spinFermionicCross (spinPairAction U X)=spinPairAction U (spinFermionicCross X) := by
  simp only [spinFermionicCross,spinPairAction,Matrix.transpose_mul,Matrix.transpose_transpose,
    mul_neg,neg_mul,mul_assoc]

theorem actual_spin_singlet_determinant_character (U : SpinMatrix) (s : ℂ) :
    spinPairAction U (spinSinglet s)=spinSinglet (U.det*s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinPairAction,spinSinglet,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two] <;> ring

theorem actual_spin_singlet_invariant (U : SpinMatrix) (hU : U.det=1) (s : ℂ) :
    spinPairAction U (spinSinglet s)=spinSinglet s := by
  rw [actual_spin_singlet_determinant_character,hU,one_mul]

theorem actual_spin_middle_decomposition (X : SpinMatrix) :
    ∃! (p : ℂ × (ℂ × ℂ × ℂ)),
      X=spinSinglet p.1+spinTriplet p.2.1 p.2.2.1 p.2.2.2 := by
  let p : ℂ × (ℂ × ℂ × ℂ) :=
    ((X 0 1-X 1 0)/2,X 0 0,(X 0 1+X 1 0)/2,X 1 1)
  refine ⟨p,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [p,spinSinglet,spinTriplet] <;> ring
  · rintro ⟨s,a,b,c⟩ H
    have E (i j : Fin 2) : X i j=(spinSinglet s+spinTriplet a b c) i j :=
      congrFun (congrFun H i) j
    have A := E 0 0
    have B := E 0 1
    have C := E 1 0
    have D := E 1 1
    simp only [spinSinglet,spinTriplet,Matrix.add_apply,Matrix.of_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one,zero_add] at A B C D
    change (s,a,b,c)=p
    unfold p
    rw [A,B,C,D]
    congr 2 <;> ring

theorem actual_spin_crossing_eigenchannels (s a b c : ℂ) :
    spinFermionicCross (spinSinglet s)=spinSinglet s ∧
      spinFermionicCross (spinTriplet a b c)=-(spinTriplet a b c) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [spinFermionicCross,spinSinglet,spinTriplet]

#print axioms actual_rest_fock_CAR
#print axioms actual_exterior_Fock_creation_covariance
#print axioms actual_rest_little_group_multiplication
#print axioms actual_rest_occupancy_action
#print axioms actual_pair_crossing_intertwines_little_group
#print axioms actual_spin_singlet_determinant_character
#print axioms actual_spin_singlet_invariant
#print axioms actual_spin_middle_decomposition
#print axioms actual_spin_crossing_eigenchannels

end
end SAQG.Quantum.Section05
