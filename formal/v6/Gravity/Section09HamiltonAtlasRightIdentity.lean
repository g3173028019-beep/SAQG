import Gravity.Section09HamiltonSlopeEndpoint
import Gravity.Section09HamiltonAtlasExteriorPhysical
import Gravity.Section09HamiltonDonorAtlasWeight

/-! The actual differential and its finite native atlas right inverse,
before invoking Hamilton's inverse theorem. The checked physical
donor slopes and joint tame families enter on their same open domain. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
open Set Filter Metric
open scoped Topology BigOperators
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.Smooth9.RingMask

variable {ι E F : Type*} {K : Set Coord}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]

/-- The finite sum takes precisely the charts used by the forward atlas,
and inserts the physical exterior correction once. -/
def originalPhysicalAtlasRightMap
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K)
    (donor : E→N.charts→ValidPackedDonor) (x : E) : F→ₗ[ℝ]E :=
  originalPackedExteriorCorrection S T + ∑ i : N.charts,(donor x i).correction S T

theorem original_physical_atlas_right_map_apply
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K)
    (donor : E→N.charts→ValidPackedDonor) (x : E) (k : F) :
    originalPhysicalAtlasRightMap S T O N donor x k =
      originalPackedExteriorCorrection S T k + ∑ i : N.charts,(donor x i).correction S T k := by
  simp only [originalPhysicalAtlasRightMap,LinearMap.add_apply,LinearMap.sum_apply]

/-- On the same open chart as the actual forward map, the literal
cutoff/exterior split yields `D Fwd ∘ R = 1` and joint tameness of R.
Scalar donor slopes are the ones furnished by the direct physical atlas
readback. No inverse equation or separate derivative is assumed. -/
theorem original_actual_atlas_differential_right_inverse
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (χ : PhysicalTargetWeight)
    (p : ChartParameters) (X₀ : MovingInput→MovingInput)
    (U : Set E) (oU : IsOpen U) (Fwd : E→F) (P : E→TorusCover→HamiltonPhysicalRow→ℝ)
    (classicalLinear : StandardBastianiLinearDifferential S.graded T.graded)
    (forward : SmoothTameOn S.grade T.grade U Fwd)
    (partition : ∀ q,χ.value q≠0→∑ C∈N.charts,atlasWeight O N C q=1)
    (active : ∀ b∈U,∀ q,χ.value q≠0→∀ C∈N.charts,∀ l : Lattice,
      q-latticeVector l∈closedBall C.center C.bump.rOut→atlasWeight O N C q≠0→
        encodeHamiltonPhysical (packedActualPhysicalPair p X₀ (S.read b) (q-latticeVector l))=P b q)
    (read : ∀ b∈U,∀ q,T.read (Fwd b) q=χ.value q • P b q+
      (1-χ.value q) • packedForwardExteriorRead (S.read b q))
    (donor : E→N.charts→ValidPackedDonor)
    (slope : ∀ x∈U,∀ k (i : N.charts) q r,
      HasDerivAt (fun t : ℝ=>T.read (Fwd (x+t • (donor x i).correction S T k)) q r)
        (χ.value q*(atlasWeight O N i.1 q*T.read k q r)) 0)
    (joint : ∀ i,SmoothTameOn (productGrade S.grade T.grade) S.grade
      (U×ˢuniv) (fun z : E×F=>(donor z.1 i).correction S T z.2))
    (exteriorStandard : StandardLinearTorusPairRoute S T S) :
    ∃ D : E→E→L[ℝ]F, IsActualDifferentialOn U Fwd D ∧
      (∀ x∈U,∀ k,D x (originalPackedExteriorCorrection S T k +
        ∑ i : N.charts,(donor x i).correction S T k)=k) ∧
      SmoothTameOn (productGrade S.grade T.grade) S.grade (U×ˢuniv)
        (fun z : E×F=>originalPhysicalAtlasRightMap S T O N donor z.1 z.2) := by
  classical
  let e := (N.charts.equivFin).symm
  let θ (j : Fin N.charts.card) := atlasPhysicalTargetWeight O N (e j).1
  let piece (j : Fin N.charts.card) (x : E) := (donor x (e j)).correction S T
  let out (_ : E) := originalPackedExteriorCorrection S T
  have parts (q : TorusCover) (hq : χ.value q≠0) : ∑ j,(θ j).value q=1 := by
    change (∑ j,atlasWeight O N (e j).1 q)=1
    exact (Equiv.sum_comp e (fun j : N.charts=>atlasWeight O N j.1 q)).trans
      ((Finset.sum_coe_sort N.charts (fun j=>atlasWeight O N j q)).trans (partition q hq))
  obtain ⟨D,dD,_⟩ := actual_differential_of_forward_tame S.graded T.graded classicalLinear oU Fwd forward
  have rows (x : E) (hx : x∈U) (k : F) (i : Fin N.charts.card)
      (q : TorusCover) (r : HamiltonPhysicalRow) :
      T.read (D x (piece i x k)) q r=
        χ.value q*T.read (physicalTargetMultiplier T (θ i) k) q r := by
    rw [original_eleven_target_split_read]
    exact original_scalar_differential_from_split_native_path T U Fwd D dD hx (piece i x k)
      q r (T.continuous_read_row q r) _ _ (EventuallyEq.rfl) (slope x hx k (e i) q r)
  have exterior (x : E) (hx : x∈U) (k : F) (q : TorusCover) (r : HamiltonPhysicalRow) :
      T.read (D x (out x k)) q r=(1-χ.value q)*T.read k q r :=
    original_scalar_differential_from_split_native_path T U Fwd D dD hx (out x k)
      q r (T.continuous_read_row q r) _ _ (EventuallyEq.rfl)
      (original_direct_packed_physical_atlas_exterior_slope S T O N χ p X₀ U oU Fwd P
        partition active read x hx k q r)
  have G := original_Hamilton_preweighted_eleven_inverse_jointly_tame S.graded T U oU
    (fun x=>(D x).toLinearMap) θ χ.value parts piece out rows exterior
    (fun i=>joint (e i)) (original_packed_exterior_correction_is_jointly_tame S T U oU exteriorStandard)
  have explicit (x : E) (k : F) :
      actualPreweightedInverse piece out x k=originalPhysicalAtlasRightMap S T O N donor x k := by
    rw [original_physical_atlas_right_map_apply]
    simp only [actualPreweightedInverse,LinearMap.add_apply,LinearMap.sum_apply,piece,out]
    rw [Equiv.sum_comp e (fun i : N.charts=>(donor x i).correction S T k)]
  refine ⟨D,dD,?_,smoothTameOn_congrOn _ _ _ (fun z _=>explicit z.1 z.2) G.2⟩
  intro x hx k
  rw [←original_physical_atlas_right_map_apply,←explicit]
  exact G.1 x hx k

#print axioms original_physical_atlas_right_map_apply
#print axioms original_actual_atlas_differential_right_inverse
end SAQG.Sections.Gravity.Hamilton09
