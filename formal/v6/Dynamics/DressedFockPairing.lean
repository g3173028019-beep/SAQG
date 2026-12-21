import Dynamics.DressedMountQuadratic

/-! Discrete Parseval for the true algebraic finite-support oscillator
graph. No finite occupation truncation, external matrix element, or
completion of an unbounded oscillator is assumed. -/
noncomputable section
namespace SAQG.Full.Dynamics.DressedMountFock
open Finsupp
set_option maxHeartbeats 1000000
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem actual_raising_lowering_transpose (a : α) (n m : Occupation α) :
    raising a (ket n) m=star (lowering a (ket m) n) := by
  rw [raising_ket,lowering_ket]
  by_cases h : m=n+oneQuantum a
  · subst m
    have hn : n+oneQuantum a-oneQuantum a=n := by
      funext k
      exact Nat.add_sub_cancel _ _
    have ha : (n+oneQuantum a) a=n a+1 := by simp [oneQuantum]
    simp [hn,ha,ket]
  · by_cases hm : m a=0
    · simp [hm,ket,Finsupp.single_apply,h,Ne.symm h]
    · have hn : n≠m-oneQuantum a := by
        intro hnm
        apply h
        rw [hnm]
        funext k
        by_cases hk : k=a
        · subst k
          simp [oneQuantum,Pi.add_apply,Pi.sub_apply,Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]
        · simp [oneQuantum,Pi.add_apply,Pi.sub_apply,hk]
      simp [ket,Finsupp.single_apply,h,Ne.symm h,hn,Ne.symm hn]

theorem actual_coordinate_transpose (σ : ℝ) (a : α) (n m : Occupation α) :
    coord (σ:ℂ) a (ket n) m=star (coord (σ:ℂ) a (ket m) n) := by
  have h := actual_raising_lowering_transpose a n m
  have h' := congrArg star (actual_raising_lowering_transpose a m n)
  simp only [star_star] at h'
  simp only [coord,LinearMap.smul_apply,LinearMap.add_apply,Finsupp.smul_apply,Finsupp.add_apply,
    smul_eq_mul,star_mul,star_add,Complex.star_def,Complex.conj_ofReal]
  simp only [Complex.star_def] at h h'
  rw [h,←h',add_comm]
  exact mul_comm _ _

theorem actual_fock_linear_ket_expansion (T : State α →ₗ[ℂ] State α)
    (f : State α) (m : Occupation α) :
    T f m=∑ n ∈ f.support, f n*T (ket n) m := by
  have h : (∑ n ∈ f.support, f n • ket n)=f := by
    simp only [ket,smul_single_one]
    exact Finsupp.sum_single f
  let ev : State α →ₗ[ℂ] ℂ := Finsupp.lapply m
  change ev (T f)=_
  conv_lhs => rw [←h]
  simp only [map_sum,map_smul,ev,Finsupp.lapply_apply,smul_eq_mul]

def EntryAdjoint (T U : State α →ₗ[ℂ] State α) : Prop :=
  ∀ n m, T (ket n) m=star (U (ket m) n)

theorem entryAdjoint_comp
    (A A' B B' : State α →ₗ[ℂ] State α)
    (ha : EntryAdjoint A A') (hb : EntryAdjoint B B') :
    EntryAdjoint (A.comp B) (B'.comp A') := by
  intro n m
  rw [LinearMap.comp_apply,LinearMap.comp_apply,actual_fock_linear_ket_expansion A,
    actual_fock_linear_ket_expansion B']
  let F := B (ket n)
  let G := A' (ket m)
  change (∑ k ∈ F.support, F k*A (ket k) m)=star (∑ k ∈ G.support, G k*B' (ket k) n)
  let L := F.support∪G.support
  have hf : (∑ k ∈ F.support, F k*A (ket k) m)=∑ k ∈ L,F k*A (ket k) m := by
    apply Finset.sum_subset Finset.subset_union_left
    intro k _ hk
    simp [Finsupp.notMem_support_iff.mp hk]
  have hg : (∑ k ∈ G.support, G k*B' (ket k) n)=∑ k ∈ L,G k*B' (ket k) n := by
    apply Finset.sum_subset Finset.subset_union_right
    intro k _ hk
    simp [Finsupp.notMem_support_iff.mp hk]
  rw [hf,hg,star_sum]
  apply Finset.sum_congr rfl
  intro k _
  change B (ket n) k*A (ket k) m=star (A' (ket m) k*B' (ket k) n)
  rw [ha k m,hb n k,star_mul]

theorem actual_fock_vacuum_adjoint_square
    (T U : State α →ₗ[ℂ] State α) (h : EntryAdjoint U T) :
    U (T vacuum) (0:Occupation α)=
      ((∑ n ∈ (T vacuum).support, ‖T vacuum n‖^2 : ℝ):ℂ) := by
  rw [actual_fock_linear_ket_expansion U,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i 0]
  simpa only [vacuum,Complex.ofReal_pow,Complex.star_def] using Complex.mul_conj' (T vacuum i)

#print axioms actual_raising_lowering_transpose
#print axioms actual_coordinate_transpose
#print axioms entryAdjoint_comp
#print axioms actual_fock_vacuum_adjoint_square
end SAQG.Full.Dynamics.DressedMountFock
