import Gravity.Section09HamiltonPeriodicRowEvaluation
import Gravity.Section09HamiltonBastianiDifferential
import Gravity.Section09HamiltonPreweightedLift
import Gravity.Section09MovingSplitDifferentialGlue

/-! Close the Hamilton application from the real periodic scalar path
derivatives. The global differential is obtained from the same forward
smooth tame map, so neither a differential nor its right inverse is a
separate assumption of this integration step. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology BigOperators
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]

theorem original_section09_lift_from_same_periodic_path_slopes {n : ℕ}
    (p : TameFrechetGrade E) (T : PhysicalTarget F) (H : HamiltonIII113 p T.graded)
    (classicalLinear : StandardBastianiLinearDifferential p T.graded)
    (U : Set E) (openU : IsOpen U) (Φ : E → F)
    (forwardTame : SmoothTameOn (fun j => p.seminorms j) T.grade U Φ)
    (θ : Fin n → PhysicalTargetWeight) (w : PhysicalTargetWeight)
    (partition : ∀ q,w.value q ≠ 0 → ∑ i,(θ i).value q = 1)
    (piece : Fin n → E → F →ₗ[ℝ] E) (outside : E → F →ₗ[ℝ] E)
    (pieceRows : ∀ x ∈ U, ∀ k i q r,
      HasDerivAt (fun t : ℝ => T.read (Φ (x+t • piece i x k)) q r)
        (w.value q*((θ i).value q*T.read k q r)) 0)
    (outsideRows : ∀ x ∈ U, ∀ k q r,
      HasDerivAt (fun t : ℝ => T.read (Φ (x+t • outside x k)) q r)
        ((1-w.value q)*T.read k q r) 0)
    (pieceTame : ∀ i,SmoothTameOn (productGrade (fun j=>p.seminorms j) T.grade)
      (fun j=>p.seminorms j) (U ×ˢ univ) (fun z : E×F=>piece i z.1 z.2))
    (outsideTame : SmoothTameOn (productGrade (fun j=>p.seminorms j) T.grade)
      (fun j=>p.seminorms j) (U ×ˢ univ) (fun z : E×F=>outside z.1 z.2))
    (x₀ : E) (x₀U : x₀∈U)
    (fixed : StandardFixedElevenTargetMultiplication T.graded T)
    (smaller : Set TorusCover) (one : ∀ a∈smaller,w.value a=1)
    (physical exterior : E→TorusCover→MaterialSmallMatrix×ℝ)
    (realized : ∀ x∈U,∀ a∈smaller,decodePhysicalTargetField T (Φ x) a=
      filledOutput w.value (physical x) (exterior x) a) :
    ∀ᶠ wanted in 𝓝 (Φ x₀),∃ x∈U,∀ a∈smaller,
      physical x a=decodePhysicalTargetField T wanted a := by
  obtain ⟨D,dD,_⟩ := actual_differential_of_forward_tame p T.graded classicalLinear openU Φ forwardTame
  refine original_section09_preweighted_lift_with_physical_extension p T H U openU Φ D
    forwardTame dD θ w partition piece outside ?_ ?_ pieceTame outsideTame x₀ x₀U
    fixed smaller one physical exterior realized
  · intro x hx k i q r
    rw [original_eleven_target_split_read]
    exact original_scalar_differential_from_split_native_path T U Φ D dD hx (piece i x k)
      q r (T.continuous_read_row q r) _ _ (Filter.EventuallyEq.rfl) (pieceRows x hx k i q r)
  · intro x hx k q r
    exact original_scalar_differential_from_split_native_path T U Φ D dD hx (outside x k)
      q r (T.continuous_read_row q r) _ _ (Filter.EventuallyEq.rfl) (outsideRows x hx k q r)

#print axioms original_section09_lift_from_same_periodic_path_slopes
end SAQG.Sections.Gravity.Hamilton09
