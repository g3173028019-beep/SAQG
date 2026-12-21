import Release.AtomicInversion
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The reserved atomic response is the actual ordered clamped/released
determinant ratio. Its first finite-resolution cut is strictly negative
in the metric-only prescription. Retaining the original Gaussian record
variables instead keeps their determinant as an exact algebraic factor. -/
namespace SAQG.Release.Section32
open SAQG.Release.AtomicInversion
open Set Finset Matrix
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem original_reserved_finite_metric_determinant_negative
    {n : ℕ} (A : Atomic n) (hreserve : 0<A.reserve)
    (W : ℝ→ℝ→ℝ) (closed : ∀ s y,s≤4*y→W s y=0)
    (openPos : ∀ s y,4*y<s→0<W s y) :
    ∃ r : Fin (n+1)→ℝ,
      (∀ i : Fin n,r i.castSucc ∈ Ioo (A.mass i.castSucc) (A.mass i.succ)) ∧
      A.mass (Fin.last n)<r (Fin.last n) ∧
      (∀ z≥0,Real.log (clamped A (-z))=
        (∑ i,Real.log (1+z/r i))-(∑ i,Real.log (1+z/A.mass i))) ∧
      (∀ s,4*A.mass 0 < s → s < 4*r 0 →
        (∑ i,W s (r i))-(∑ i,W s (A.mass i))<0) := by
  obtain ⟨r,inside,last,P⟩ := reserved_normalized_product A hreserve
  have L (i : Fin (n+1)) : A.mass i<r i := by
    induction i using Fin.lastCases with
    | last => exact last
    | cast i => exact (inside i).1
  have M (i : Fin (n+1)) : r 0≤r i := by
    by_cases E : i=0
    · rw [E]
    · have I : 0 < i.val := by
        by_contra nI
        apply E
        apply Fin.ext
        change i.val=0
        omega
      have hn : 0 < n := by have Imax := i.isLt; omega
      let j : Fin n := ⟨0,hn⟩
      have j0 : j.castSucc=(0:Fin (n+1)) := rfl
      have je : j.succ ≤ i := by change 1 ≤ i.val; omega
      have jj := (inside j).2
      rw [j0] at jj
      exact (jj.trans_le ((A.ordered.monotone je).trans (L i).le)).le
  refine ⟨r,inside,last,?_,?_⟩
  · intro z hz
    have Hr (i : Fin (n+1)) : 0<1+z/r i :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hz ((A.mass_pos i).trans (L i)).le)
    have Hc (i : Fin (n+1)) : 0<1+z/A.mass i :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hz (A.mass_pos i).le)
    rw [P z hz,Real.log_div (prod_pos (fun i _=>Hr i)).ne' (prod_pos (fun i _=>Hc i)).ne',
      Real.log_prod (fun i _=>(Hr i).ne'),Real.log_prod (fun i _=>(Hc i).ne')]
  · intro s hs hr
    have Wpos (i : Fin (n+1)) : 0≤W s (A.mass i) := by
      by_cases h : s≤4*A.mass i
      · rw [closed s _ h]
      · exact (openPos s _ (lt_of_not_ge h)).le
    have Wr (i : Fin (n+1)) : W s (r i)=0 := closed s _ (hr.le.trans (by linarith only [M i]))
    have clampedPos : 0<∑ i,W s (A.mass i) :=
      (openPos s _ hs).trans_le (Finset.single_le_sum (fun i _=>Wpos i) (Finset.mem_univ 0))
    simp only [Wr,Finset.sum_const_zero,zero_sub,neg_lt_zero]
    exact clampedPos

theorem original_gaussian_record_determinant_retained
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I ℝ) (B : Matrix I J ℝ) (C : Matrix J I ℝ)
    (D : Matrix J J ℝ) [Invertible D]
    (hD : 0<D.det) (hS : 0<(A-B*⅟D*C).det) :
    let S := A-B*⅟D*C
    (Matrix.fromBlocks A B C D).det=D.det*S.det ∧
    Real.log (Matrix.fromBlocks A B C D).det=Real.log D.det+Real.log S.det := by
  intro S
  have E := Matrix.det_fromBlocks₂₂ A B C D
  exact ⟨E,by rw [E,Real.log_mul hD.ne' hS.ne']⟩

#print axioms original_reserved_finite_metric_determinant_negative
#print axioms original_gaussian_record_determinant_retained
end
end SAQG.Release.Section32
