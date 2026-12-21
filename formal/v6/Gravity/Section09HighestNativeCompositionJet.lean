import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic

/-! When two actual paths share all lower jets, the top jet of a native
coordinate map changes only by its genuine differential applied to the
top jet difference. This is the one-block term of Faà di Bruno, with
all other blocks strictly smaller and explicitly cancelled. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open Set Filter
open scoped ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

private def fullJetPartition (n : ℕ) (hn : 0<n) : OrderedFinpartition n where
  length := 1
  partSize _ := n
  partSize_pos _ := hn
  emb _ := id
  emb_strictMono _ := strictMono_id
  parts_strictMono := Subsingleton.strictMono _
  disjoint := by
    intro i _ j _ ne
    exact (ne (Subsingleton.elim i j)).elim
  cover j := ⟨0,j,rfl⟩

private theorem ordered_nonfull_has_smaller_parts {n : ℕ} (hn : 0<n)
    (p : OrderedFinpartition n) (h : p≠fullJetPartition n hn) (m : Fin p.length) :
    p.partSize m<n := by
  by_contra! H
  have total : ∑ i, p.partSize i=n := by
    simpa using Fintype.card_congr p.equivSigma
  have hm : p.partSize m=n := le_antisymm (p.partSize_le m) H
  have rest : ∑ i∈(Finset.univ.erase m),p.partSize i=0 := by
    have A := Finset.sum_erase_add (Finset.univ : Finset (Fin p.length))
      p.partSize (Finset.mem_univ m)
    rw [total,hm] at A
    omega
  have E (i : Fin p.length) : i=m := by
    by_contra ne
    have B := Finset.single_le_sum (f:=p.partSize) (fun k _=>Nat.zero_le _) (Finset.mem_erase.mpr
      ⟨ne,Finset.mem_univ i⟩)
    rw [rest] at B
    exact (not_le_of_gt (p.partSize_pos i)) B
  have ss : Subsingleton (Fin p.length) := ⟨fun i j=>(E i).trans (E j).symm⟩
  have hlen : p.length=1 := by
    have H := Fintype.card_le_one_iff_subsingleton.mpr ss
    simp only [Fintype.card_fin] at H
    have N := p.length_pos hn
    omega
  have hp : ∀ i,p.partSize i=n := by intro i; rw [E i,hm]
  apply h
  cases p with
  | mk len sizes pos emb mono sorted disj cover =>
    change len=1 at hlen
    subst len
    change ∀ i,sizes i=n at hp
    obtain rfl : sizes=fun _=>n := funext hp
    have EQ : emb=fun _=>id := funext (fun i=>(mono i).eq_id)
    subst emb
    rfl

theorem original_native_composition_highest_temporal_jet
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (φ : X→Y) (f g : ℝ→X) (q : ℝ) (n : ℕ) (hn : 0<n)
    (hφ : ContDiffAt ℝ n φ (f q))
    (hf : ContDiffAt ℝ n f q) (hg : ContDiffAt ℝ n g q)
    (lower : ∀ k<n,iteratedDeriv k g q=iteratedDeriv k f q) :
    iteratedDeriv n (φ ∘ g) q-iteratedDeriv n (φ ∘ f) q=
      fderiv ℝ φ (f q) (iteratedDeriv n g q-iteratedDeriv n f q) := by
  have qeq : g q=f q := lower 0 hn
  have hφ' : ContDiffAt ℝ n φ (g q) := qeq ▸ hφ
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition hφ' hg le_rfl,
    iteratedDeriv_vcomp_eq_sum_orderedFinpartition hφ hf le_rfl,
    ←Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem (fullJetPartition n hn) (Finset.mem_univ _)]
  · change iteratedFDeriv ℝ 1 φ (g q) (fun _=>iteratedDeriv n g q)-
      iteratedFDeriv ℝ 1 φ (f q) (fun _=>iteratedDeriv n f q)=_
    rw [qeq,iteratedFDeriv_one_apply,iteratedFDeriv_one_apply,map_sub]
  · intro p _ hp
    have E : (fun j=>iteratedDeriv (p.partSize j) g q)=
        (fun j=>iteratedDeriv (p.partSize j) f q) :=
      funext (fun j=>lower _ (ordered_nonfull_has_smaller_parts hn p hp j))
    rw [E,qeq,sub_self]

#print axioms original_native_composition_highest_temporal_jet
end
end SAQG.Sections.Gravity.MaterialGramConnection
