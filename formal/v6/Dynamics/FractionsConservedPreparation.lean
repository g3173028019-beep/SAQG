import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! §19, main.tex 5702–5723: deterministic conserved readout through
both insertions. A pointwise direct-sum block multiplication derives
the positive conditional two-point average. The normalized prepared
vectors and their correlation with the register are genuine inputs. -/
namespace SAQG.Full.Dynamics.Fractions
open Matrix
open scoped BigOperators
noncomputable section

variable {I : Type} [Fintype I] {X : I→Type} [∀ i,Fintype (X i)]

abbrev BlockOperator (X : I→Type) := (i : I)→Matrix (X i) (X i) ℂ

def preparedState (c : I→ℂ) (ψ : (i : I)→X i→ℂ) : (i : I)→X i→ℂ :=
  fun i x => c i*ψ i x

def conditionalPair (A B : BlockOperator X) (ψ : (i : I)→X i→ℂ) (i : I) : ℂ :=
  ∑ x : X i,star (ψ i x)*((A i*B i) *ᵥ ψ i) x

def readoutBlockPair (A B : BlockOperator X) (c : I→ℂ) (ψ : (i : I)→X i→ℂ) : ℂ :=
  ∑ i : I,conditionalPair A B (preparedState c ψ) i

theorem conserved_two_point_actual (A B : BlockOperator X) (c : I→ℂ)
    (ψ : (i : I)→X i→ℂ) :
    readoutBlockPair A B c ψ=
      ∑ i : I,((Complex.normSq (c i) : ℝ):ℂ)*conditionalPair A B ψ i := by
  unfold readoutBlockPair
  apply Finset.sum_congr rfl
  intro i _
  have hstate : preparedState c ψ i=c i • ψ i := rfl
  unfold conditionalPair
  simp_rw [hstate,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,star_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [←Complex.mul_conj]
  rw [show (starRingEnd ℂ) (c i)=star (c i) from rfl]
  ring

theorem preparation_weights_probability (c : I→ℂ) (hn : ∑ i : I,Complex.normSq (c i)=1) :
    (∀ i,0≤Complex.normSq (c i)) ∧ ∑ i : I,Complex.normSq (c i)=1 :=
  ⟨fun i => Complex.normSq_nonneg (c i),hn⟩

theorem independent_preparation_weights (c : I→ℂ) (d : J→ℂ) [Fintype J]
    (hc : ∑ i : I,Complex.normSq (c i)=1) (hd : ∑ j : J,Complex.normSq (d j)=1) :
    (∑ i : I,∑ j : J,Complex.normSq (c i*d j))=1 := by
  simp_rw [Complex.normSq_mul,←Finset.mul_sum,hd,mul_one,hc]

#print axioms conserved_two_point_actual
#print axioms preparation_weights_probability
#print axioms independent_preparation_weights
end
end SAQG.Full.Dynamics.Fractions
