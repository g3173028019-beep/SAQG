import Gravity.Section09HamiltonPackedCarrier
import Gravity.Section09HamiltonExteriorReadback
import Gravity.Section09HamiltonPeriodicRowEvaluation

/-! Exterior hypothesis for the actual PackedSectionSlot Hamilton
endpoint. The same exterior correction supplies both the actual
differential rows and the jointly smooth tame family. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Filter
open scoped Topology
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection

variable {E F : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]

theorem original_actual_packed_exterior_hamilton_conditions
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (U : Set E) (oU : IsOpen U) (Φ : E→F) (D : E→E→L[ℝ]F)
    (dΦ : IsActualDifferentialOn U Φ D)
    (physical : (TorusCover→(HamiltonCoord⊕Fin 4)→ℝ)→TorusCover→MaterialSmallMatrix×ℝ)
    (χ : PhysicalTargetWeight)
    (nativeRead : ∀ x∈U,∀ q,T.read (Φ x) q =
      encodeHamiltonPhysical (filledOutput χ.value (physical (originalPackedInteriorRows S x))
        (packedExteriorPhysicalField S x) q))
    (route : StandardLinearTorusPairRoute S T S) :
    (∀ x∈U,∀ k q r,T.read (D x (originalPackedExteriorCorrection S T k)) q r =
      (1-χ.value q)*T.read k q r) ∧
    SmoothTameOn (productGrade S.grade T.grade) S.grade (U×ˢuniv)
      (fun z : E×F=>originalPackedExteriorCorrection S T z.2) :=
  ⟨original_packed_exterior_filled_forward_rows S T U oU Φ D dΦ T.continuous_read_row
      physical χ nativeRead,
    original_packed_exterior_correction_is_jointly_tame S T U oU route⟩

#print axioms original_actual_packed_exterior_hamilton_conditions
end SAQG.Sections.Gravity.Hamilton09
