import Foundation.WessZuminoGlobalFinitePeriod

/-! Conventional WZ normalization: the real matrix Cartan integral is
divided by 12π. The subgroup of extension ambiguities for a genuine finite
closed smooth chain acts trivially on the exponentiated integer-level
term. This neither prescribes a level from the local area equations nor
constructs a global gauged boundary trivialization. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

theorem wzNormalized_integerLevel_phase_of_period (s : ℝ) (k m : ℤ)
    (hs : s = (m:ℝ)*(24*Real.pi^2)) :
    Complex.exp (((k : ℝ)*(s/(12*Real.pi)) : ℝ) * Complex.I) = 1 := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have he : (k : ℝ)*(s/(12*Real.pi)) = ((k*m : ℤ) : ℝ)*(2*Real.pi) := by
    rw [hs,Int.cast_mul]
    field_simp <;> ring
  rw [he]
  push_cast
  simpa only [Int.cast_mul,mul_assoc] using Complex.exp_int_mul_two_pi_mul_I (k*m)

theorem wzActualSU3_closed_chain_integerLevel_phase
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (F : ι → LocalWZSimplex3) (c : ι → ℤ) (owner : ι × Fin 4 → κ)
    (hTrace : ∀ a b : ι × Fin 4, owner a = owner b → ∀ z ∈ Icc (0:Duffy2) 1,
      (F a.1).field (Fin.insertNth a.2 0 (wzDuffy2 z)) =
        (F b.1).field (Fin.insertNth b.2 0 (wzDuffy2 z)))
    (hCycle : ∀ j, (∑ a : ι × Fin 4, if owner a = j then c a.1*wzSimplexFaceSign a.2 else 0) = 0)
    (k : ℤ) :
    Complex.exp (((k : ℝ)*
      ((∑ i,(c i : ℝ)*∫ x in wzClosedSimplex3,wzLocalSU3Cartan (F i) x)/(12*Real.pi)) : ℝ) *
        Complex.I) = 1 := by
  obtain ⟨m,hm⟩ := wzActualSU3_closed_chain_integerPeriod F c owner hTrace hCycle
  exact wzNormalized_integerLevel_phase_of_period _ k m hm

end SAQG.Foundation.WessZumino

#print axioms SAQG.Foundation.WessZumino.wzActualSU3_closed_chain_integerLevel_phase
