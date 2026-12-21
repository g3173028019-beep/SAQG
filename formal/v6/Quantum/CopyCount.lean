import Mathlib.Algebra.QuaternionBasis
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open scoped Quaternion BigOperators
namespace SAQG.Quantum

/-- On one real half space, two anticommuting real complex structures
constitute a genuine quaternion action. The rank tower proves divisibility
without assuming a decomposition into pre-existing octets. -/
theorem quaternionic_half_dimension {E : Type*} [AddCommGroup E] [Module ℝ E]
    (I J : Module.End ℝ E) (hI : I*I = -1) (hJ : J*J = -1)
    (hIJ : J*I = -(I*J)) : 4 ∣ Module.finrank ℝ E := by
  let q : QuaternionAlgebra.Basis (Module.End ℝ E) (-1 : ℝ) 0 (-1) :=
    ⟨I,J,I*J,by simpa using hI,by simpa using hJ,rfl,by simpa using hIJ⟩
  let ρ : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ E := QuaternionAlgebra.lift q
  letI : Module ℍ[ℝ] E := Module.compHom E ρ.toRingHom
  letI : IsScalarTower ℝ ℍ[ℝ] E := by
    constructor
    intro t q x
    change (ρ (t • q)) x = t • ((ρ q) x)
    rw [map_smul, LinearMap.smul_apply]
  refine ⟨Module.finrank ℍ[ℝ] E, ?_⟩
  simpa only [Quaternion.finrank_eq_four] using
    (Module.finrank_mul_finrank ℝ ℍ[ℝ] E).symm

/-- A vanishing real four-variable polynomial on an open set implies all
its coefficients vanish. Here the same Clifford implication is proved
from the equivalent global identity, hence tests at axes and their sums
are legal. -/
theorem clifford_from_global_square {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Fin 4 → Module.End ℝ E)
    (square : ∀ r : Fin 4 → ℝ, (∑ i, r i • G i)^2 = (∑ i, (r i)^2) • 1) :
    (∀ i, G i * G i = 1) ∧ (∀ i j, i ≠ j → G i*G j = -(G j*G i)) := by
  classical
  have hs (i : Fin 4) : G i * G i = 1 := by
    simpa [Pi.single_apply, Finset.sum_ite_eq', pow_two] using (square (Pi.single i 1))
  refine ⟨hs, ?_⟩
  intro i j hij
  have h (k : Fin 4) : ((Pi.single i (1:ℝ) + Pi.single j 1 : Fin 4 → ℝ) k)^2 =
      (Pi.single i (1:ℝ) : Fin 4 → ℝ) k+(Pi.single j 1 : Fin 4 → ℝ) k := by
    by_cases hi : k = i <;> by_cases hj : k = j <;>
      simp_all [Pi.single_apply, Pi.add_apply, eq_comm]
  have h2 := square (Pi.single i 1 + Pi.single j 1)
  simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib] at h2
  have hh : ∀ k : Fin 4, ((Pi.single i (1:ℝ) : Fin 4 → ℝ) k + (Pi.single j 1 : Fin 4 → ℝ) k)^2 =
      (Pi.single i (1:ℝ) : Fin 4 → ℝ) k + (Pi.single j 1 : Fin 4 → ℝ) k := h
  simp_rw [hh, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul, one_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
  have hz : G i*G j+G j*G i = 0 := by
    rw [pow_two,add_mul,mul_add,mul_add,hs i,hs j,add_smul,one_smul] at h2
    exact add_right_cancel (show (G i*G j+G j*G i)+(1+1) = 0+(1+1) by simpa only [zero_add, add_assoc, add_left_comm, add_comm] using h2)
  exact eq_neg_of_add_eq_zero_left hz

end SAQG.Quantum
