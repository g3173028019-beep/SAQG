import Gravity.Section09HamiltonExteriorPacking
import Gravity.Section09MovingSplitDifferentialGlue

/-! The actual same-state exterior path changes neither the immersion
nor the axial map. Its exact first derivative is the eleven-channel
response `(1-χ)k`; the target is never divided by a cutoff. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Filter Matrix
open scoped Topology ContDiff Matrix
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection

private theorem encode_filled_physical_row
    (χ : TorusCover→ℝ) (phys ext : TorusCover→MaterialSmallMatrix×ℝ)
    (q : TorusCover) (r : HamiltonPhysicalRow) :
    encodeHamiltonPhysical (filledOutput χ phys ext q) r =
      χ q*encodeHamiltonPhysical (phys q) r+(1-χ q)*encodeHamiltonPhysical (ext q) r := by
  unfold encodeHamiltonPhysical
  cases e : physicalOutputRow r with
  | none => rfl
  | some row =>
    rcases row with ⟨i,j⟩
    rfl

variable {I E F : Type*} [Fintype I]
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]

def packedExteriorPhysicalField
    (S : RealTorusCinf (I⊕HamiltonPhysicalRow) E) (x : E) :
    TorusCover→MaterialSmallMatrix×ℝ :=
  fun q=>decodeHamiltonPhysical (originalPackedExteriorRows S x q)

theorem original_packed_filled_exterior_axis_exact_path
    (S : RealTorusCinf (I⊕HamiltonPhysicalRow) E) (T : PhysicalTarget F)
    (physical : (TorusCover→I→ℝ)→TorusCover→MaterialSmallMatrix×ℝ)
    (χ : PhysicalTargetWeight) (x : E) (k : F) (q : TorusCover) (r : HamiltonPhysicalRow) (t : ℝ) :
    let R := originalPackedExteriorCorrection S T k
    encodeHamiltonPhysical (filledOutput χ.value
      (physical (originalPackedInteriorRows S (x+t • R)))
      (packedExteriorPhysicalField S (x+t • R)) q) r =
      χ.value q * encodeHamiltonPhysical (physical (originalPackedInteriorRows S x) q) r +
      (1-χ.value q)*(originalPackedExteriorRows S x q r+t*T.read k q r) := by
  intro R
  rw [encode_filled_physical_row,original_packed_exterior_path_interior]
  unfold packedExteriorPhysicalField
  rw [original_Hamilton_encode_decoded_eleven,original_packed_exterior_path_outside]

theorem original_packed_exterior_source_first_derivative
    (S : RealTorusCinf (I⊕HamiltonPhysicalRow) E) (T : PhysicalTarget F)
    (physical : (TorusCover→I→ℝ)→TorusCover→MaterialSmallMatrix×ℝ)
    (χ : PhysicalTargetWeight) (x : E) (k : F) (q : TorusCover) (r : HamiltonPhysicalRow) :
    let R := originalPackedExteriorCorrection S T k
    HasDerivAt (fun t : ℝ=>encodeHamiltonPhysical (filledOutput χ.value
      (physical (originalPackedInteriorRows S (x+t • R)))
      (packedExteriorPhysicalField S (x+t • R)) q) r)
      ((1-χ.value q)*T.read k q r) 0 := by
  intro R
  let a := χ.value q * encodeHamiltonPhysical (physical (originalPackedInteriorRows S x) q) r
  let b := originalPackedExteriorRows S x q r
  have H := ((((hasDerivAt_id (0:ℝ)).mul_const (T.read k q r)).const_add b).const_mul
    (1-χ.value q)).const_add a
  refine (by simpa only [id_eq,one_mul] using H :
    HasDerivAt (fun t : ℝ=>a+(1-χ.value q)*(b+t*T.read k q r))
      ((1-χ.value q)*T.read k q r) 0).congr_of_eventuallyEq ?_
  exact Eventually.of_forall (original_packed_filled_exterior_axis_exact_path S T physical χ x k q r)

theorem original_packed_exterior_filled_forward_rows
    (S : RealTorusCinf (I⊕HamiltonPhysicalRow) E) (T : PhysicalTarget F)
    (U : Set E) (oU : IsOpen U) (Φ : E→F) (D : E→E→L[ℝ]F)
    (dΦ : IsActualDifferentialOn U Φ D)
    (eval : ∀ q r,Continuous (fun a : F=>T.read a q r))
    (physical : (TorusCover→I→ℝ)→TorusCover→MaterialSmallMatrix×ℝ)
    (χ : PhysicalTargetWeight)
    (nativeRead : ∀ x∈U,∀ q, T.read (Φ x) q=
      encodeHamiltonPhysical (filledOutput χ.value (physical (originalPackedInteriorRows S x))
        (packedExteriorPhysicalField S x) q)) :
    ∀ x∈U,∀ k q r,T.read (D x (originalPackedExteriorCorrection S T k)) q r=
      (1-χ.value q)*T.read k q r := by
  intro x hx k q r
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
  let h := fun t : ℝ=>encodeHamiltonPhysical (filledOutput χ.value
      (physical (originalPackedInteriorRows S (ray t)))
      (packedExteriorPhysicalField S (ray t)) q) r
  apply original_scalar_differential_from_split_native_path T U Φ D dΦ hx R q r
    (eval q r) h ((1-χ.value q)*T.read k q r)
  · exact near.mono fun t ht=>congrFun (nativeRead (ray t) ht q) r
  · exact original_packed_exterior_source_first_derivative S T physical χ x k q r

#print axioms original_packed_filled_exterior_axis_exact_path
#print axioms original_packed_exterior_source_first_derivative
#print axioms original_packed_exterior_filled_forward_rows
end SAQG.Sections.Gravity.Hamilton09
