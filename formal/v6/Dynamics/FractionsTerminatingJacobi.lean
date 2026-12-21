import Dynamics.FractionsJacobiMeasure

/-! §19's full-rank branch when the recurrence terminates. Cutting at
a measured zero off-diagonal discards no path at any order, not just
the first 2R−1 nonconstant moments. -/
namespace SAQG.Full.Dynamics.Fractions
open MeasureTheory
noncomputable section

theorem JacobiCoefficients.terminated_cutPath_eq_path (J : JacobiCoefficients) (R : ℕ)
    (hR : 0<R) (wall : J.upper (R-1)=0) (n i : ℕ) :
    J.cutPath R n i=J.path n i := by
  induction n generalizing i with
  | zero =>
    by_cases h : i=0
    · subst i; simp [JacobiCoefficients.cutPath,JacobiCoefficients.path,hR]
    · simp [JacobiCoefficients.cutPath,JacobiCoefficients.path,h]
  | succ n ih =>
    by_cases hi : i<R
    · change (if i<R then J.step (J.cutPath R n) i else 0)=J.step (J.path n) i
      rw [ite_eq_left hi,show J.cutPath R n=J.path n from funext ih]
    · have h₀ : i≠0 := by omega
      have hZero (j : ℕ) (hj : R≤j) : J.path n j=0 :=
        (ih j).symm.trans (J.cutPath_outside R n j hj)
      rw [J.cutPath_outside R (n+1) i (by omega),JacobiCoefficients.path,
        JacobiCoefficients.step,ite_eq_right h₀,hZero i (by omega),hZero (i+1) (by omega),
        mul_zero,mul_zero,zero_add]
      by_cases he : i=R
      · rw [he,wall,zero_mul,zero_add]
      · rw [hZero (i-1) (by omega),mul_zero,zero_add]

theorem MeasuredJacobi.terminated_all_moments {μ : Measure ℝ} (A : MeasuredJacobi μ)
    (R : ℕ) (hR : 0<R) (wall : A.J.upper (R-1)=0) (n : ℕ) :
    compressedMoment A.J R hR n=transformedMoment μ n := by
  unfold compressedMoment
  rw [←A.J.cutPath_eq_compressed_power R n ⟨0,hR⟩,
    A.J.terminated_cutPath_eq_path R hR wall n 0,A.path_measured_moment]

#print axioms JacobiCoefficients.terminated_cutPath_eq_path
#print axioms MeasuredJacobi.terminated_all_moments
end
end SAQG.Full.Dynamics.Fractions
