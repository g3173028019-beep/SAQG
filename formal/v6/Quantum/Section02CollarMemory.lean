import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! §2.1 keeps the finite resolved interior state at an extended
meeting. Exact block evolution gives a causal eliminated history,
not an instantaneous map of exposed endpoint states. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace SAQG.Quantum.Section02

variable {E C : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup C] [Module ℂ C]

structure CollarStep (E C : Type*) [AddCommGroup E] [Module ℂ E] [AddCommGroup C] [Module ℂ C] where
  endStep : E →ₗ[ℂ] E
  fromCollar : C →ₗ[ℂ] E
  toCollar : E →ₗ[ℂ] C
  collarStep : C →ₗ[ℂ] C

def CollarStep.advance (B : CollarStep E C) (p : E×C) : E×C :=
  (B.endStep p.1+B.fromCollar p.2,B.toCollar p.1+B.collarStep p.2)

def CollarStep.path (B : CollarStep E C) (p : E×C) : ℕ→E×C
  | 0 => p
  | n+1 => B.advance (B.path p n)

theorem original_actual_retained_collar_history (B : CollarStep E C) (p : E×C) (n : ℕ) :
    (B.path p n).2 =
      (B.collarStep^n) p.2+
        ∑ j ∈ Finset.range n,(B.collarStep^j) (B.toCollar (B.path p (n-(j+1))).1) := by
  induction n with
  | zero => simp [CollarStep.path]
  | succ n ih =>
    rw [CollarStep.path]
    change B.toCollar (B.path p n).1+B.collarStep (B.path p n).2=_
    rw [ih,map_add,map_sum,Finset.sum_range_succ',pow_succ',mul_apply_eq_comp]
    have hs :
        (∑ j ∈ Finset.range n, B.collarStep
          ((B.collarStep^j) (B.toCollar (B.path p (n-(j+1))).1))) =
        ∑ j ∈ Finset.range n, (B.collarStep^(j+1)) (B.toCollar (B.path p (n+1-(j+1+1))).1) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ',mul_apply_eq_comp]
      have h : n+1-(j+1+1)=n-(j+1) := by omega
      rw [h]
    rw [hs]
    simp only [pow_zero,one_apply_eq_self]
    have hh : n+1-(0+1)=n := by omega
    rw [hh]
    abel

theorem original_actual_eliminated_endpoint_memory (B : CollarStep E C) (p : E×C) (n : ℕ) :
    (B.path p (n+1)).1=B.endStep (B.path p n).1+
      B.fromCollar ((B.collarStep^n) p.2)+
      ∑ j ∈ Finset.range n,
        B.fromCollar ((B.collarStep^j) (B.toCollar (B.path p (n-(j+1))).1)) := by
  rw [CollarStep.path,CollarStep.advance,original_actual_retained_collar_history,map_add,map_sum,←add_assoc]

/-- Replacing the retained collar with a single instantaneous operation
would identify physically distinct initial collar preparations. -/
theorem original_actual_hidden_collar_no_endpoint_only
    (B : CollarStep E C) (y : C) (hy : B.fromCollar y≠0) :
    ¬∃ f : E→E, ∀ p : E×C, (B.path p 1).1=f p.1 := by
  rintro ⟨f,hf⟩
  have h₁ := hf (0,y)
  have h₂ := hf (0,0)
  simp [CollarStep.path,CollarStep.advance] at h₁ h₂
  exact hy (h₁.trans h₂.symm)

/-- Even when the collar always starts empty, its nonlinear advertised
instantaneous replacement cannot reproduce both first two steps for
all exposed inputs if the true round-trip coupling is nonzero. -/
theorem original_actual_empty_collar_no_memoryless_step
    (B : CollarStep E C) (x : E) (hx : B.fromCollar (B.toCollar x)≠0) :
    ¬∃ f : E→E, ∀ (z : E) (n : ℕ), (B.path (z,0) (n+1)).1=f (B.path (z,0) n).1 := by
  rintro ⟨f,hf⟩
  have h₁ (z : E) : B.endStep z=f z := by
    simpa [CollarStep.path,CollarStep.advance] using hf z 0
  have h₂ : B.endStep (B.endStep x)+B.fromCollar (B.toCollar x)=f (B.endStep x) := by
    simpa [CollarStep.path,CollarStep.advance] using hf x 1
  rw [←h₁] at h₂
  exact hx ((add_eq_left.mp h₂))

#print axioms original_actual_retained_collar_history
#print axioms original_actual_eliminated_endpoint_memory
#print axioms original_actual_hidden_collar_no_endpoint_only
#print axioms original_actual_empty_collar_no_memoryless_step
end SAQG.Quantum.Section02
