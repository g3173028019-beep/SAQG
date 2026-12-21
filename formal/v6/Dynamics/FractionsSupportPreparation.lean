import Dynamics.FractionsJacobiSpectral

/-! The literal direct-sum support preparation in (exp:jacobi).
The residual amplitudes come from the constant polynomial vector,
not fitted weights; their genuine orthogonal-coordinate squares are
the same weights used in the checked spectral moment identity. -/
namespace SAQG.Full.Dynamics.Fractions
open Matrix
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def preparedSupportVector (R : ℕ) (p₀ : ℝ) : Option (Fin R)→ℝ
  | none => Real.sqrt p₀
  | some k => Real.sqrt (1-p₀)*firstBasis R k

theorem exact_oneSupportRegister_norm (R : ℕ) (hR : 0<R) (p₀ : ℝ) (hp : 0≤p₀) (hp₁ : p₀≤1) :
    (∑ k : Option (Fin R),preparedSupportVector R p₀ k^2)=1 := by
  classical
  let i₀ : Fin R := ⟨0,hR⟩
  rw [Fintype.sum_option]
  rw [Finset.sum_eq_single i₀]
  · simp only [preparedSupportVector,firstBasis,i₀,ite_true,mul_one,Real.sq_sqrt hp,
      Real.sq_sqrt (sub_nonneg.mpr hp₁)]
    ring
  · intro j _ hj
    have h : j.val≠0 := fun e => hj (Fin.ext e)
    simp [preparedSupportVector,firstBasis,h]
  · simp

def preparedSupportSpectralAmplitude (J : JacobiCoefficients) (R : ℕ) (p₀ : ℝ)
    (i : Fin R) : ℝ :=
  ∑ j : Fin R,(J.cutMatrix_hermitian R).eigenvectorUnitary j i*preparedSupportVector R p₀ (some j)

theorem exact_oneSupportRegister_atom (R : ℕ) (p₀ : ℝ) (hp : 0≤p₀) :
    preparedSupportVector R p₀ none^2=p₀ := by
  unfold preparedSupportVector
  exact Real.sq_sqrt hp

theorem exact_oneSupportRegister_spectral_weights (J : JacobiCoefficients) (R : ℕ)
    (hR : 0<R) (p₀ : ℝ) (hp₁ : p₀≤1) (i : Fin R) :
    preparedSupportSpectralAmplitude J R p₀ i^2=(1-p₀)*jacobiWeights J R hR i := by
  classical
  let i₀ : Fin R := ⟨0,hR⟩
  unfold preparedSupportSpectralAmplitude
  rw [Finset.sum_eq_single i₀]
  · simp only [preparedSupportVector,firstBasis,i₀,ite_true,mul_one,mul_pow,
      Real.sq_sqrt (sub_nonneg.mpr hp₁),jacobiWeights]
    ring
  · intro j _ hj
    have h : j.val≠0 := fun e => hj (Fin.ext e)
    simp [preparedSupportVector,firstBasis,h]
  · simp

#print axioms exact_oneSupportRegister_norm
#print axioms exact_oneSupportRegister_atom
#print axioms exact_oneSupportRegister_spectral_weights
end
end SAQG.Full.Dynamics.Fractions
