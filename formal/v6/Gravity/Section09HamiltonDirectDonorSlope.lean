import Gravity.Section09HamiltonPackedDonorGlobalSlope
import Gravity.Section09HamiltonDirectForwardMatchedAtlas

/-! Slopes of the exact selected-representative direct forward map.
The donor representative need only agree with the selected physical
pair on its actual enlarged support; the native output is not asserted
periodic on the unwrapped covering space. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
open Set Filter Metric
open scoped Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]
variable {ι : Type*} {K : Set Coord}
local notation "d" => originalMaterialSpacetimeDirections
local notation "e" => originalMaterialSpacetimeDual

theorem original_direct_native_packed_immersion
    (S : RealTorusCinf PackedSectionSlot E) (X₀ : MovingInput→MovingInput) (b : E) :
    actualPackedImmersion S X₀ b=packedNativeImmersion X₀ (S.read b) := rfl

theorem original_direct_native_packed_axial
    (S : RealTorusCinf PackedSectionSlot E) (b : E) :
    actualPackedCoordinates S id b=hActualAxialMap (packedNativeAxialCover (S.read b)) := rfl

private theorem encode_pair_lin (a b : ℝ) (g h : MaterialSmallMatrix×ℝ) :
    encodeHamiltonPhysical (a • g+b • h)=a • encodeHamiltonPhysical g+b • encodeHamiltonPhysical h := by
  funext j
  simp only [Pi.add_apply,Pi.smul_apply,encodeHamiltonPhysical]
  cases r : physicalOutputRow j with
  | none => rfl
  | some ij => rcases ij with ⟨i,j⟩; rfl

theorem original_direct_native_filled_encoding
    (S : RealTorusCinf PackedSectionSlot E) (p : ChartParameters) (X₀ : MovingInput→MovingInput)
    (χ : PhysicalTargetWeight) (b : E) (a : TorusCover) :
    encodeHamiltonPhysical (actualPackedHamiltonOutput S p X₀ id
      (fun y=>χ.value (packedNativeIndex y)) 0 b (hNormalizedSite a)) =
    χ.value a • encodeHamiltonPhysical (packedActualPhysicalPair p X₀ (S.read b) a)+
      (1-χ.value a) • packedForwardExteriorRead (S.read b a) := by
  have K : packedNativeIndex (hNormalizedSite a)=a := spacetimeChart.apply_symm_apply a
  have ext : actualPackedExterior S 0 b (hNormalizedSite a)=
      decodeHamiltonPhysical (packedForwardExteriorRead (S.read b a)) := by
    unfold actualPackedExterior packedExteriorRead
    rw [K]
    exact zero_add _
  unfold actualPackedHamiltonOutput packedActualPhysicalPair filledOutput
  rw [ext,original_direct_native_packed_immersion,original_direct_native_packed_axial]
  simp only [K]
  let y := packedForwardExteriorRead (S.read b a)
  let g:=actualHamiltonPhysicalOutput p (packedNativeImmersion X₀ (S.read b))
      (hActualAxialMap (packedNativeAxialCover (S.read b))) (hNormalizedSite a)
  change encodeHamiltonPhysical (χ.value a • g+(1-χ.value a) • decodeHamiltonPhysical y)=
    χ.value a • encodeHamiltonPhysical g+(1-χ.value a) • y
  rw [encode_pair_lin,original_Hamilton_encode_decoded_eleven]

private theorem original_donor_translates_sub_stable (D : ValidPackedDonor) (a : TorusCover)
    (l : Lattice) (A : a∉translates D.center (D.radius+D.slack)) :
    a-latticeVector l∉translates D.center (D.radius+D.slack) := by
  rintro ⟨j,J⟩
  apply A
  refine ⟨l+j,?_⟩
  rw [latticeVector_add,←sub_sub]
  exact J

namespace ValidPackedDonor

theorem original_actual_periodic_donor_weight_is_atlas (D : ValidPackedDonor)
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (C : NativeMaskChart O)
    (same : ∀ a,D.wgt (hNormalizedSite a)=originalNativeTargetWeight O N C a) :
    D.originalPeriodicDonorWeight.value=atlasWeight O N C := by
  have A : (fun z : ℝ×TorusCover=>D.wgt (hNormalizedSite z.2)) =
      (fun z : ℝ×TorusCover=>originalNativeTargetWeight O N C z.2) :=
    funext (fun z=>same z.2)
  funext a
  change periodize (fun z : ℝ×TorusCover=>D.wgt (hNormalizedSite z.2)) (0,a)=_
  rw [A,original_native_target_weight_periodizes_exactly]

theorem original_direct_atlas_donor_slope
    (D : ValidPackedDonor) (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (C : NativeMaskChart O)
    (χ : PhysicalTargetWeight) (part : ∀ a,χ.value a≠0→∑ C∈N.charts,atlasWeight O N C a=1)
    (U : Set E) (oU : IsOpen U) (Fwd : E→F) (X₀ : MovingInput→MovingInput)
    (read : ∀ b∈U,∀ a,T.read (Fwd b) a=
      χ.value a • physicalForwardAtRepresentative O N χ part D.L.p X₀ (S.read b) a+
      (1-χ.value a) • packedForwardExteriorRead (S.read b a))
    (paddedOverlap : ∀ b∈U,∀ a∈closedBall D.center (D.radius+D.slack),χ.value a≠0 →
      encodeHamiltonPhysical (packedActualPhysicalPair D.L.p X₀ (S.read b) a)=
        physicalForwardAtRepresentative O N χ part D.L.p X₀ (S.read b) a)
    (activeOverlap : ∀ b∈U,∀ a,χ.value a≠0→∀ C l,IsActiveForwardRepresentative O N a C l →
      encodeHamiltonPhysical (packedActualPhysicalPair D.L.p X₀ (S.read b) (a-latticeVector l))=
        physicalForwardAtRepresentative O N χ part D.L.p X₀ (S.read b) a)
    (weight : ∀ a,D.wgt (hNormalizedSite a)=originalNativeTargetWeight O N C a)
    (x : E) (hx : x∈U) (k : F)
    (deck : ∀ y j,D.Ψ (y+torusLattice j)=D.Ψ y+torusLattice j)
    (coord : D.L.d=d) (dual : D.dual=e)
    (ψeq : actualPackedCoordinates S id x=hActualAxialMap D.Ψ)
    (sym : ∀ a i j,D.H T k (hNormalizedSite (D.Ψ a)) i j=D.H T k (hNormalizedSite (D.Ψ a)) j i)
    (base : ∀ a∈closedBall D.center (D.radius+D.slack),χ.value a≠0 →
      actualPackedImmersion S X₀ x =ᶠ[𝓝[hamiltonPhysicalSlice] (hNormalizedSite a)] D.L.X)
    (moved : ∀ a∈closedBall D.center (D.radius+D.slack),χ.value a≠0 →
      actualPackedImmersion S X₀ x =ᶠ[𝓝[hamiltonPhysicalSlice] (hNormalizedSite (D.Ψ a))] D.L.X)
    (reg : ∀ a∈closedBall D.center (D.radius+D.slack),χ.value a≠0 → ∀ᶠ t : ℝ in 𝓝 (0:ℝ),
      HamiltonHorizontalPathRegular D.L.p
        (actualPackedImmersion S X₀ (x+t • D.correction S T k))
        (fullHamiltonMaterialLine D.L.X (D.W T k) t)
        (actualPackedCoordinates S id (x+t • D.correction S T k))
        (materialAxialRetreat d (D.ξ T k) t ∘ hActualAxialMap D.Ψ) (hNormalizedSite a))
    (regOff : ∀ a, (∃ C∈N.charts,a∈closedBall C.center C.bump.rOut) →
      a∉translates D.center (D.radius+D.slack) → χ.value a≠0 →
      ∀ᶠ t : ℝ in 𝓝 (0:ℝ), HamiltonHorizontalPathRegular D.L.p
        (actualPackedImmersion S X₀ (x+t • D.correction S T k))
        (actualPackedImmersion S X₀ x)
        (actualPackedCoordinates S id (x+t • D.correction S T k))
        (actualPackedCoordinates S id x) (hNormalizedSite a)) :
    ∀ a j,HasDerivAt (fun t : ℝ=>T.read (Fwd (x+t • D.correction S T k)) a j)
      (χ.value a*(atlasWeight O N C a*T.read k a j)) 0 := by
  let v:=D.correction S T k
  let H:=fun y=>χ.value (packedNativeIndex y)
  let : IsTopologicalAddGroup E := S.graded.topologicalAdd
  let : ContinuousSMul ℝ E := S.graded.continuousSMul
  let ray:=fun t : ℝ=>x+t • v
  have rc : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
  have r0 : ray 0=x := by simp [ray]
  have U0 : U∈𝓝 (ray 0) := by rw [r0]; exact oU.mem_nhds hx
  have near : ∀ᶠ t in 𝓝 (0:ℝ),ray t∈U := rc.continuousAt.tendsto U0
  let n (a : TorusCover) (j : HamiltonPhysicalRow) (t : ℝ) :=
    encodeHamiltonPhysical (actualPackedHamiltonOutput S D.L.p X₀ id H 0
      (ray t) (hNormalizedSite a)) j
  let P (b : E) := physicalForwardAtRepresentative O N χ part D.L.p X₀ (S.read b)
  have readback (a b : TorusCover) (j : HamiltonPhysicalRow) (val : χ.value a=χ.value b)
      (ext : ∀ u : E,S.read u a=S.read u b)
      (phys : ∀ u∈U,χ.value a≠0→encodeHamiltonPhysical (packedActualPhysicalPair D.L.p X₀ (S.read u) b)=P u a) :
      (fun t : ℝ=>T.read (Fwd (ray t)) a j)=ᶠ[𝓝 (0:ℝ)] n b j := by
    filter_upwards [near] with t ht
    unfold n
    rw [original_direct_native_filled_encoding,read (ray t) ht a,ext (ray t)]
    by_cases z : χ.value a=0
    · rw [←val,z,zero_smul,zero_smul]
    · rw [phys (ray t) ht z,val]
  have W := D.original_actual_periodic_donor_weight_is_atlas O N C weight
  intro a j
  by_cases zero : χ.value a=0
  · have Z := original_packed_zero_window_interior_rows S D.L.p X₀ id H 0 x v
      (hNormalizedSite a) (by change χ.value (packedNativeIndex (hNormalizedSite a))=0
                              rw [show packedNativeIndex (hNormalizedSite a)=a from spacetimeChart.apply_symm_apply a,zero])
      (D.original_periodic_donor_exterior_read_zero S T k _)
    have Y : HasDerivAt (n a j) 0 0 := by
      unfold n encodeHamiltonPhysical
      cases r : physicalOutputRow j with
      | none => exact Z.2
      | some ij => exact Z.1 ij.1 ij.2
    rw [zero,zero_mul]
    exact Y.congr_of_eventuallyEq (readback a a j rfl (fun _=>rfl)
      (fun _ _ h=>False.elim (h zero)))
  by_cases G : a∈translates D.center (D.radius+D.slack)
  · obtain ⟨l,L⟩:=G
    let b:=a-latticeVector l
    have bEq : b+torusLattice l=a := sub_add_cancel _ _
    have bIn : b∈ball D.center D.paddedRadius :=
      mem_ball.mpr ((mem_closedBall.mp L).trans_lt D.radius_lt_pad)
    have move (u : F) : T.read u a=T.read u b := bEq ▸ T.periodic u b l
    have value : χ.value a=χ.value b := bEq ▸ χ.periodic b l
    have weightA : atlasWeight O N C a=D.wgt (hNormalizedSite b) := by
      rw [←W]
      exact (bEq ▸ D.originalPeriodicDonorWeight.periodic b l).trans
        (D.original_periodic_donor_weight_at_padded b bIn)
    have index : H (hNormalizedSite b)=χ.value b := congrArg χ.value (spacetimeChart.apply_symm_apply b)
    have Q := D.original_packed_donor_padded_native_slope S T X₀ id H 0 x k b deck bIn coord dual ψeq
      (original_hActualAxialMap_smooth _ D.smoothΨ) (fun h=>base b L (index ▸ h))
      (fun h=>moved b L (index ▸ h)) (fun h=>reg b L (index ▸ h))
      (fun _=>original_hActualAxialMap_coordinate_plane _ D.smoothΨ _) (fun _=>sym b) j
    have R := readback b b j rfl (fun _=>rfl) (fun u hu h=>paddedOverlap u hu b L h)
    rw [value,weightA,move k,←mul_assoc,←index]
    exact (Q.congr_of_eventuallyEq R).congr_of_eventuallyEq
      (Eventually.of_forall (fun t=>congrFun (move (Fwd (ray t))) j))
  · obtain ⟨C',l,hC⟩ := original_direct_forward_has_active_representative O N a (part a zero)
    let b:=a-latticeVector l
    have bEq : b+torusLattice l=a := sub_add_cancel _ _
    have value : χ.value a=χ.value b := bEq ▸ χ.periodic b l
    have B₀ := original_donor_translates_sub_stable D a l G
    have Q := D.original_packed_donor_off_translates_slope S T X₀ id χ 0 x k b deck B₀ ψeq
      (regOff b ⟨C',hC.1,hC.2.1⟩ B₀) j
    rw [←W,D.original_periodic_donor_weight_off_translates a G,zero_mul,mul_zero]
    exact Q.congr_of_eventuallyEq (readback a b j value (fun u=>bEq ▸ S.periodic u b l)
      (fun u hu h=>activeOverlap u hu a h C' l hC))

#print axioms original_direct_native_filled_encoding
#print axioms original_actual_periodic_donor_weight_is_atlas
#print axioms original_direct_atlas_donor_slope
end ValidPackedDonor
end SAQG.Sections.Gravity.Hamilton09
