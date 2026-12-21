import Gravity.Section09HamiltonActualAtlasEndpoint
import Gravity.Section09HamiltonDirectDonorEndpoint
import Gravity.Section09HamiltonDirectForwardInner

/-! The final Hamilton call on the single moving physical atlas.
The physical forward rows, donor slopes and smaller-tube recovery
are all derived here, not assumed as scalar slope identities. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter Metric
open scoped Topology BigOperators ContDiff
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialExterior
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9.RingMask

variable {ι E F : Type*} {K : Set Coord}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]

theorem original_same_sites_packed_Hamilton_finite_lift
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (H : HamiltonIII113 S.graded T.graded)
    (classicalLinear : StandardBastianiLinearDifferential S.graded T.graded)
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (χ : PhysicalTargetWeight)
    (part : ∀ a,χ.value a≠0→∑ C∈N.charts,atlasWeight O N C a=1)
    (p : ChartParameters) (X₀ : MovingInput→MovingInput)
    (U : Set E) (oU : IsOpen U) (Fwd : E→F)
    (forward : SmoothTameOn S.grade T.grade U Fwd)
    (read : ∀ b∈U,∀ a,T.read (Fwd b) a=
      χ.value a • physicalForwardAtRepresentative O N χ part p X₀ (S.read b) a+
        (1-χ.value a) • packedForwardExteriorRead (S.read b a))
    (centered : ∀ C∈N.charts,C.center∈normalizedRing)
    (R : NativeMaskChart O→E→MovingInput→CorrectionBackgroundProfile)
    (collar : NativeMaskChart O→Set MovingInput)
    (valid : ∀ b∈U,∀ C∈N.charts,(currentPackedForwardSite p X₀ (S.read b) (R C b)).Valid (collar C))
    (sites : ∀ b∈U,∀ C∈N.charts,∀ q∈closedBall C.center C.bump.rOut,
      hNormalizedSite q∈collar C ∧ hNormalizedSite (packedNativeAxialCover (S.read b) q)∈collar C)
    (activeRef : ∀ b∈U,∀ C∈N.charts,∀ q∈closedBall C.center C.bump.rOut,
      (∀ᶠ z in 𝓝 (hNormalizedSite q),X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z)) ∧
      (∀ᶠ z in 𝓝 (hNormalizedSite (packedNativeAxialCover (S.read b) q)),
        X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z)))
    (D : E→N.charts→ValidPackedDonor)
    (sameP : ∀ b∈U,∀ i,(D b i).L.p=p)
    (sameD : ∀ b∈U,∀ i,(D b i).L.d=originalMaterialSpacetimeDirections)
    (dual : ∀ b∈U,∀ i,(D b i).dual=originalMaterialSpacetimeDual)
    (sameX : ∀ b∈U,∀ i,(D b i).L.X=actualPackedImmersion S X₀ b)
    (sameΨ : ∀ b∈U,∀ i,actualPackedCoordinates S id b=hActualAxialMap (D b i).Ψ)
    (weight : ∀ b∈U,∀ (i : N.charts) a,
      (D b i).wgt (hNormalizedSite a)=originalNativeTargetWeight O N i.1 a)
    (padCenter : ∀ b∈U,∀ i,(D b i).center∈normalizedRing)
    (padRadius : ∀ b∈U,∀ i,0<(D b i).radius+(D b i).slack)
    (padProfile : N.charts→E→MovingInput→CorrectionBackgroundProfile)
    (padCollar : N.charts→Set MovingInput)
    (padValid : ∀ b∈U,∀ i,(currentPackedForwardSite p X₀ (S.read b) (padProfile i b)).Valid (padCollar i))
    (padSites : ∀ a∈U,∀ (i : N.charts) b,b∈U→
      ∀ q∈closedBall (D a i).center ((D a i).radius+(D a i).slack),χ.value q≠0 →
        hNormalizedSite q∈padCollar i ∧ hNormalizedSite (packedNativeAxialCover (S.read b) q)∈padCollar i)
    (padRef : ∀ a∈U,∀ (i : N.charts) b,b∈U→
      ∀ q∈closedBall (D a i).center ((D a i).radius+(D a i).slack),
        (∀ᶠ z in 𝓝 (hNormalizedSite q),X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z)) ∧
        (∀ᶠ z in 𝓝 (hNormalizedSite (packedNativeAxialCover (S.read b) q)),
          X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z)))
    (joint : ∀ i,SmoothTameOn (productGrade S.grade T.grade) S.grade
      (U×ˢuniv) (fun z : E×F=>(D z.1 i).correction S T z.2))
    (exteriorStandard : StandardLinearTorusPairRoute S T S)
    (ref : E) (href : ref∈U)
    (fixed : StandardFixedElevenTargetMultiplication T.graded T)
    (smaller : Set TorusCover) (one : ∀ q∈smaller,χ.value q=1)
    (inner : smaller⊆⋃ C∈N.charts,C.inner O) :
    ∀ᶠ wanted in 𝓝 (Fwd ref),∃ x∈U,∀ q∈smaller,
      packedActualPhysicalPair p X₀ (S.read x) q=decodePhysicalTargetField T wanted q := by
  let P := fun b : E=>physicalForwardAtRepresentative O N χ part p X₀ (S.read b)
  have per (b : E) : Function.Periodic (S.read b) angularCoverTranslation := by
    have eq : angularCoverTranslation=torusLattice angularLattice := by
      funext i
      by_cases h : i=3 <;> simp [angularCoverTranslation,torusLattice,angularLattice,h]
    rw [eq]
    exact fun x=>S.periodic b x angularLattice
  have active (b : E) (hb : b∈U) (x : TorusCover) (hx : χ.value x≠0)
      (C : NativeMaskChart O) (hC : C∈N.charts) (k : Lattice)
      (hk : x-latticeVector k∈closedBall C.center C.bump.rOut) (hw : atlasWeight O N C x≠0) :
      encodeHamiltonPhysical (packedActualPhysicalPair p X₀ (S.read b) (x-latticeVector k))=P b x := by
    apply original_physical_forward_selected_agrees O N χ part p X₀ (S.read b) x hx _ ⟨hC,hk,hw⟩
    intro C₁ C₂ k₁ k₂ h₁ h₂
    obtain ⟨b₁,m₁⟩ := sites b hb C₁ h₁.1 _ h₁.2.1
    obtain ⟨b₂,m₂⟩ := sites b hb C₂ h₂.1 _ h₂.2.1
    exact original_ring_centered_physical_overlap_from_two_valid_sites p X₀ (S.read b) (S.smooth b) (per b)
      C₁ C₂ (centered C₁ h₁.1) (centered C₂ h₂.1) x k₁ k₂ h₁.2.1 h₂.2.1 _ _ _ _
      (valid b hb C₁ h₁.1) (valid b hb C₂ h₂.1) b₁ m₁ b₂ m₂
      (fun q hq=>hq.elim (activeRef b hb C₁ h₁.1 q) (activeRef b hb C₂ h₂.1 q))
  refine original_Hamilton_lift_same_native_atlas_partitions S T H classicalLinear O N χ p X₀ U oU
    Fwd P forward part active read (fun i x=>(D x i).correction S T) ?_ joint exteriorStandard
    ref href fixed smaller one ?_
  · intro x hx k i q r
    have toRead (b : E) (hb : b∈U) (a : TorusCover) :
        T.read (Fwd b) a=χ.value a • physicalForwardAtRepresentative O N χ part (D x i).L.p X₀ (S.read b) a+
          (1-χ.value a) • packedForwardExteriorRead (S.read b a) := by
      rw [sameP x hx i]
      exact read b hb a
    exact (D x i).original_direct_atlas_donor_rows_from_same_sites S T O N i.1 χ part U oU Fwd X₀ toRead
      (weight x hx i) x hx k (sameD x hx i) (dual x hx i) (sameΨ x hx i) (sameX x hx i)
      centered R collar (by simpa only [sameP x hx i] using valid) sites activeRef
      (padCenter x hx i) (padRadius x hx i) (padProfile i) (padCollar i)
      (by simpa only [sameP x hx i] using (fun b hb=>padValid b hb i))
      (fun b hb q hq hz=>padSites x hx i b hb q hq hz)
      (fun b hb q hq=>padRef x hx i b hb q hq) q r
  · intro x hx q hq
    have R := original_actual_forward_readback_on_smaller_native_tube O N χ part p X₀ (S.read x)
      q (one q hq) (inner hq) centered (per x) (S.smooth x) (fun C=>R C x) collar
      (valid x hx) (sites x hx) (activeRef x hx) (T.read (Fwd x) q) (read x hx q)
    simpa only [read x hx q,one q hq,one_smul,sub_self,zero_smul,add_zero] using R

#print axioms original_same_sites_packed_Hamilton_finite_lift
end SAQG.Sections.Gravity.Hamilton09
