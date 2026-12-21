import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! The literal density 2F on opposite ordinary-frame faces in §21
(leading-order orthonormal coordinates). No frame current is assumed. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set
open scoped BigOperators
noncomputable section

theorem ordinary_frame_box_charge_flux {n : ℕ}
    (a b : Fin (n+1) → ℝ) (hab : a≤b) (i : Fin (n+1))
    (F : (Fin (n+1)→ℝ) → ℝ)
    (D : (Fin (n+1)→ℝ) → (Fin (n+1)→ℝ) →L[ℝ] ℝ)
    (hF : ∀ x, HasFDerivAt F (D x) x)
    (hI : IntegrableOn (fun x => D x (Pi.single i 1)) (Icc a b)) :
    2*((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (b i) y)) -
        (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (a i) y))) =
    2*(∫ x in Icc a b, D x (Pi.single i 1)) := by
  classical
  let f : Fin (n+1) → (Fin (n+1) → ℝ) → ℝ :=
    fun j x => if j=i then F x else 0
  let f' : Fin (n+1) → (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) →L[ℝ] ℝ :=
    fun j x => if j=i then D x else 0
  have hd (j : Fin (n+1)) (x : Fin (n+1)→ℝ) :
      HasFDerivAt (f j) (f' j x) x := by
    by_cases h : j=i
    · simp [f,f',h,hF]
    · simp [f,f',h,hasFDerivAt_const]
  have hsum (x : Fin (n+1)→ℝ) :
      (∑ j : Fin (n+1), f' j x (Pi.single j 1)) = D x (Pi.single i 1) := by
    rw [Finset.sum_eq_single i]
    · simp [f']
    · intro j _ hj
      simp [f',hj]
    · simp
  have HH := integral_divergence_of_hasFDerivAt_off_countable' a b hab f f' ∅
    Set.countable_empty (fun j => (continuous_iff_continuousAt.mpr
      (fun x => (hd j x).continuousAt)).continuousOn)
    (fun x _ j => hd j x) (by simpa only [hsum] using hI)
  rw [Finset.sum_eq_single i] at HH
  · have H : (∫ x in Icc a b, D x (Pi.single i 1)) =
        (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (b i) y)) -
        (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (a i) y)) := by
      simpa only [hsum,f,if_pos rfl] using HH
    rw [H]
  · intro j _ hj
    simp [f,hj]
  · simp

#print axioms ordinary_frame_box_charge_flux
end
end SAQG.Full.Dynamics
