import Gravity.Section09HamiltonPackedExterior

/-! Pointwise slopes of the actual packed forward line, before
introducing any Fréchet differential. The exact affine exterior law
is read from the filled physical forward map itself. -/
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

theorem original_actual_packed_exterior_forward_slope
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (U : Set E) (oU : IsOpen U) (Φ : E→F)
    (physical : (TorusCover→(HamiltonCoord⊕Fin 4)→ℝ)→TorusCover→MaterialSmallMatrix×ℝ)
    (χ : PhysicalTargetWeight)
    (nativeRead : ∀ x∈U,∀ q,T.read (Φ x) q =
      encodeHamiltonPhysical (filledOutput χ.value (physical (originalPackedInteriorRows S x))
        (packedExteriorPhysicalField S x) q))
    (x : E) (hx : x∈U) (k : F) (q : TorusCover) (r : HamiltonPhysicalRow) :
    HasDerivAt (fun t : ℝ=>T.read (Φ (x+t • originalPackedExteriorCorrection S T k)) q r)
      ((1-χ.value q)*T.read k q r) 0 := by
  let R := originalPackedExteriorCorrection S T k
  let : IsTopologicalAddGroup E := S.graded.topologicalAdd
  let : ContinuousSMul ℝ E := S.graded.continuousSMul
  let ray := fun t : ℝ=>x+t • R
  have rc : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
  have r0 : ray 0=x := by simp [ray]
  have U0 : U∈𝓝 (ray 0) := by
    rw [r0]
    exact oU.mem_nhds hx
  have near : ∀ᶠ t in 𝓝 (0:ℝ),ray t∈U := rc.continuousAt.tendsto U0
  refine (original_packed_exterior_source_first_derivative S T physical χ x k q r).congr_of_eventuallyEq ?_
  exact near.mono fun t ht=>congrFun (nativeRead (ray t) ht q) r

#print axioms original_actual_packed_exterior_forward_slope
end SAQG.Sections.Gravity.Hamilton09
