import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! Finite occupied Dirac sea in the ordered occupation representation.
The vacuum-to-particle-hole amplitude uses the actual creation and
annihilation signs, not supplied transition entries. -/
noncomputable section
namespace SAQG.Full.Dynamics.DressedFiniteSea
open Finsupp
set_option maxHeartbeats 950000
variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Occup (α : Type*) := α→Bool
abbrev State (α : Type*) := (Occup α)→₀ℂ

def ket (n : Occup α) : State α := Finsupp.single n 1

def beforeOccupied (ord : α ≃ Fin (Fintype.card α)) (a : α) (n : Occup α) : Finset α :=
  Finset.univ.filter (fun b => ord b<ord a ∧ n b=true)

def fermiSign (ord : α ≃ Fin (Fintype.card α)) (a : α) (n : Occup α) : ℂ :=
  (-1)^(beforeOccupied ord a n).card

def creation (ord : α ≃ Fin (Fintype.card α)) (a : α) : State α →ₗ[ℂ] State α :=
  Finsupp.lsum ℂ (fun n => (LinearMap.id : ℂ→ₗ[ℂ]ℂ).smulRight
    (if n a=true then 0 else fermiSign ord a n • ket (Function.update n a true)))

def annihilation (ord : α ≃ Fin (Fintype.card α)) (a : α) : State α →ₗ[ℂ] State α :=
  Finsupp.lsum ℂ (fun n => (LinearMap.id : ℂ→ₗ[ℂ]ℂ).smulRight
    (if n a=true then fermiSign ord a n • ket (Function.update n a false) else 0))

theorem create_if (ord : α ≃ Fin (Fintype.card α)) (a : α) (n : Occup α) :
    creation ord a (ket n)=
      if n a=true then 0 else fermiSign ord a n • ket (Function.update n a true) := by
  simp [creation,ket,Finsupp.lsum_single]

theorem annihilate_if (ord : α ≃ Fin (Fintype.card α)) (a : α) (n : Occup α) :
    annihilation ord a (ket n)=
      if n a=true then fermiSign ord a n • ket (Function.update n a false) else 0 := by
  simp [annihilation,ket,Finsupp.lsum_single]

theorem fermiSign_square_one (ord : α ≃ Fin (Fintype.card α)) (a : α) (n : Occup α) :
    fermiSign ord a n*fermiSign ord a n=1 := by
  unfold fermiSign
  rw [←mul_pow]
  simp

theorem fermiSign_self_update (ord : α ≃ Fin (Fintype.card α)) (a : α) (n : Occup α) (k : Bool) :
    fermiSign ord a (Function.update n a k)=fermiSign ord a n := by
  have H : beforeOccupied ord a (Function.update n a k)=beforeOccupied ord a n := by
    ext b
    by_cases h : b=a
    · subst b
      simp [beforeOccupied]
    · simp [beforeOccupied,Function.update_of_ne h]
  simp only [fermiSign,H]

theorem number_operator_on_occupation (ord : α ≃ Fin (Fintype.card α))
    (a : α) (n : Occup α) :
    creation ord a (annihilation ord a (ket n))=
      if n a=true then ket n else 0 := by
  by_cases h : n a=true
  · rw [annihilate_if,if_pos h,LinearMap.map_smul,create_if]
    simp only [Function.update_self,Bool.false_eq_true,ite_false,if_pos h,fermiSign_self_update,
      smul_smul,fermiSign_square_one,one_smul]
    have hs : Function.update (Function.update n a false) a true=n := by
      funext b
      by_cases hb : b=a
      · subst b; simp [h]
      · simp [Function.update_of_ne hb]
    rw [hs]
  · rw [annihilate_if,if_neg h,LinearMap.map_zero,if_neg h]

def quiet (ν : Type*) : Occup (ν⊕ν) := Sum.elim (fun _ => false) (fun _ => true)

def particleHole (ν : Type*) [DecidableEq ν] (p h : ν) : Occup (ν⊕ν) :=
  Function.update (Function.update (quiet ν) (Sum.inr h) false) (Sum.inl p) true

theorem exact_sea_particle_hole [Fintype ν] [DecidableEq ν]
    (ord : ν⊕ν ≃ Fin (Fintype.card (ν⊕ν))) (p h : ν) :
    creation ord (Sum.inl p) (annihilation ord (Sum.inr h) (ket (quiet ν))) =
      (fermiSign ord (Sum.inr h) (quiet ν)*
        fermiSign ord (Sum.inl p) (Function.update (quiet ν) (Sum.inr h) false)) •
      ket (particleHole ν p h) := by
  rw [annihilate_if,if_pos (by rfl),LinearMap.map_smul,create_if]
  have hn : Function.update (quiet ν) (Sum.inr h) false (Sum.inl p) ≠ true := by
    rw [Function.update_of_ne (by simp : (Sum.inl p : ν⊕ν)≠Sum.inr h)]
    change false ≠ true
    decide
  rw [if_neg hn,smul_smul]
  rfl

theorem empty_sea_annihilation [Fintype ν] [DecidableEq ν]
    (ord : ν⊕ν ≃ Fin (Fintype.card (ν⊕ν))) (p : ν) :
    annihilation ord (Sum.inl p) (ket (quiet ν))=0 := by simp [annihilate_if,quiet]

theorem occupied_target_blocks_off_diagonal_sea_pair [Fintype ν] [DecidableEq ν]
    (ord : ν⊕ν ≃ Fin (Fintype.card (ν⊕ν))) (i j : ν) (hij : i≠j) :
    creation ord (Sum.inr i) (annihilation ord (Sum.inr j) (ket (quiet ν)))=0 := by
  have h' : (Sum.inr i : ν⊕ν)≠Sum.inr j := Sum.inr_injective.ne hij
  rw [annihilate_if,if_pos (by rfl),LinearMap.map_smul,create_if]
  have ht : Function.update (quiet ν) (Sum.inr j) false (Sum.inr i) = true := by
    rw [Function.update_of_ne h']
    rfl
  rw [if_pos ht,smul_zero]

theorem occupied_sea_diagonal_preserves_vacuum [Fintype ν] [DecidableEq ν]
    (ord : ν⊕ν ≃ Fin (Fintype.card (ν⊕ν))) (j : ν) :
    creation ord (Sum.inr j) (annihilation ord (Sum.inr j) (ket (quiet ν)))=
      ket (quiet ν) := by
  rw [number_operator_on_occupation,if_pos (by rfl)]

#print axioms exact_sea_particle_hole
#print axioms occupied_target_blocks_off_diagonal_sea_pair
#print axioms occupied_sea_diagonal_preserves_vacuum
end SAQG.Full.Dynamics.DressedFiniteSea
