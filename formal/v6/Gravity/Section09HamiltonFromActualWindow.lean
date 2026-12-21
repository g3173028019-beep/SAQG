import Gravity.Section09HamiltonWholeAtlasLift

/-! Commit the actual periodic forward map and the actual donor data on
one common physical window. The Hamilton lift is derived on the
chosen open shrink, not supplied by an existential premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set Filter Metric
open scoped Topology BigOperators ContDiff
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialExterior
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.Smooth9.RingMask

variable {ι E F A J M Z Q : Type*} {K : Set Coord}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup J] [Module ℝ J] [UniformSpace J]
  [AddCommGroup M] [Module ℝ M] [UniformSpace M]
  [AddCommGroup Z] [Module ℝ Z] [UniformSpace Z]
  [AddCommGroup Q] [Module ℝ Q] [UniformSpace Q]

theorem original_section09_finite_smooth_lift_from_same_valid_window
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (A₀ : RealTorusCinf (Fin 4) A) (J₀ : RealTorusCinf (JetSlot (Fin 4)) J)
    (M₀ : RealTorusCinf HamiltonMetricRows M) (Z₀ : RealTorusCinf PreparedPackedRow Z)
    (std : OrdinaryPeriodicRightRules S T A₀ J₀ M₀ Z₀)
    (Q₀ : RealTorusCinf (JetSlot PackedSectionSlot) Q)
    (jet : StandardPeriodicFirstJet S Q₀) (line : StandardLinearTorusRoute S A₀)
    (comp : StandardDeckComposition Q₀ A₀)
    (pair : StandardTamePair S.grade Q₀.grade A₀.grade)
    (chain : StandardTameChain S.grade (productGrade Q₀.grade A₀.grade) Q₀.grade)
    (finish : StandardTamePair S.grade Q₀.grade Q₀.grade)
    (compose : StandardTameChain S.grade (productGrade Q₀.grade Q₀.grade) T.grade)
    (superpose : StandardPeriodicBasePairSuperposition Q₀ T)
    (H : HamiltonIII113 S.graded T.graded)
    (classicalLinear : StandardBastianiLinearDifferential S.graded T.graded)
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (χ : PhysicalTargetWeight)
    (χrep : ∀ x,χ.value x≠0→∃ k : Lattice,x-latticeVector k∈⋃ C∈N.charts,C.inner O)
    (p : ChartParameters) (X₀ : MovingInput→MovingInput)
    (U : Set E) (oU : IsOpen U) (ref : E) (href : ref∈U)
    (S₀ D₀ : Set MovingInput) (M₁ : Set (MovingInput×MovingInput))
    (sOpen : IsOpen S₀) (dOpen : IsOpen D₀) (mOpen : IsOpen M₁)
    (basis : ContDiffOn ℝ ∞ X₀ S₀) (native : SmoothPhysicalProfileChart p D₀)
    (mark : ContDiffOn ℝ ∞ (movingActualMark p) M₁)
    (forwardRef : ∀ C∈N.charts,∀ q∈closedBall C.center C.bump.rOut,
      hNormalizedSite q∈S₀ ∧ hNormalizedSite (packedNativeAxialCover (S.read ref) q)∈S₀ ∧
      packedNativeImmersion X₀ (S.read ref) (hNormalizedSite (packedNativeAxialCover (S.read ref) q))∈D₀ ∧
      actualMovingMarkJet (packedNativeImmersion X₀ (S.read ref))
        (originalMaterialSpacetimeDirections 3) (hNormalizedSite q)∈M₁)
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
    (sameΨ : ∀ b∈U,∀ i,(D b i).Ψ=commonPackedAxialAdvance S A₀ b)
    (sameΦ : ∀ b∈U,∀ i,(D b i).Φ=commonPackedAxialInverse S A₀ b)
    (smallAxial : ∀ b∈U,commonPackedAxialState S A₀ b∈packedAxialSmallSet A₀)
    (sameCenter : ∀ b∈U,∀ (i : N.charts),(D b i).center=i.1.center)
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
    (n : ℕ)
    (dom : N.charts→Set (CorrectionJet (HamiltonCoord→ℝ) n×TorusCover))
    (oDom : ∀ i,IsOpen (dom i))
    (G : N.charts→(CorrectionJet (HamiltonCoord→ℝ) n×TorusCover)→
      CorrectionJet (PreparedForcingRow→ℝ) n→L[ℝ](PackedSectionSlot→ℝ))
    (smoothG : ∀ i,ContDiffOn ℝ ∞ (G i) (dom i))
    (base : N.charts→Set (CorrectionJet (HamiltonCoord→ℝ) n×TorusCover))
    (baseC : ∀ i,IsCompact (base i))
    (radius : N.charts→ℝ) (small : ∀ i,radius i<1/2)
    (inside : ∀ i,base i⊆dom i ∩ Prod.snd ⁻¹' ball i.1.center (radius i))
    (activeWithin : ∀ a∈U,∀ (i : N.charts) x,(D a i).activeSite x→x∈closedBall i.1.center (radius i))
    (positive : ∀ (i : N.charts) (z : E×F),z.1∈U→∀ x,(D z.1 i).activeSite x→
      let v := actualCorrectionDirectionalJet coverAxis n
        (fun y j=>S.read z.1 y (.inl (.inl j))) x
      (v,x)∈base i ∧ G i (v,x)
        (actualCorrectionDirectionalJet coverAxis n ((D z.1 i).preparedDonorCoverForcing T z.2) x)=
        packedNativeDonorLocal id ((D z.1 i).W T z.2) ((D z.1 i).ξ T z.2) x)
    (fixed : StandardFixedElevenTargetMultiplication T.graded T)
    (smaller : Set TorusCover) (one : ∀ q∈smaller,χ.value q=1)
    (inner : smaller⊆⋃ C∈N.charts,C.inner O) :
    let part : ∀ a,χ.value a≠0→∑ C∈N.charts,atlasWeight O N C a=1 :=
      fun a h=>original_direct_forward_periodic_partition_of_representative O N a (χrep a h)
    ∃ (V : Set E) (Fwd : E→F), IsOpen V ∧ ref∈V ∧ V⊆U ∧
      (∀ b∈V,∀ a,T.read (Fwd b) a=
        χ.value a • physicalForwardAtRepresentative O N χ part p X₀ (S.read b) a+
          (1-χ.value a) • packedForwardExteriorRead (S.read b a)) ∧
      ∀ᶠ wanted in 𝓝 (Fwd ref),∃ x∈V,∀ q∈smaller,
        packedActualPhysicalPair p X₀ (S.read x) q=decodePhysicalTargetField T wanted q := by
  intro part
  obtain ⟨V,vO,vR,vU,Fwd,forward,read⟩ :=
    original_actual_forward_tame_from_registered_compact_charts S Q₀ A₀ T jet line comp pair chain
      finish compose superpose O N χ χrep p X₀ ref U oU href S₀ D₀ M₁ sOpen dOpen mOpen
      basis native mark forwardRef R collar valid sites centered activeRef
  refine ⟨V,Fwd,vO,vR,vU,read,?_⟩
  exact original_section09_same_actual_atlas_finite_smooth_lift S T A₀ J₀ M₀ Z₀ std H classicalLinear
    O N χ part p X₀ V vO Fwd forward read centered R collar (fun b hb=>valid b (vU hb))
    (fun b hb=>sites b (vU hb)) (fun b hb=>activeRef b (vU hb)) D
    (fun b hb=>sameP b (vU hb)) (fun b hb=>sameD b (vU hb)) (fun b hb=>dual b (vU hb))
    (fun b hb=>sameX b (vU hb)) (fun b hb=>sameΨ b (vU hb)) (fun b hb=>sameΦ b (vU hb))
    (fun b hb=>smallAxial b (vU hb)) (fun b hb=>sameCenter b (vU hb))
    (fun b hb=>weight b (vU hb)) (fun b hb=>padCenter b (vU hb)) (fun b hb=>padRadius b (vU hb))
    padProfile padCollar (fun b hb=>padValid b (vU hb))
    (fun a ha i b hb=>padSites a (vU ha) i b (vU hb))
    (fun a ha i b hb=>padRef a (vU ha) i b (vU hb))
    n dom oDom G smoothG base baseC radius small inside (fun a ha=>activeWithin a (vU ha))
    (fun i z hz=>positive i z (vU hz))
    ref vR fixed smaller one inner

#print axioms original_section09_finite_smooth_lift_from_same_valid_window
end SAQG.Sections.Gravity.Hamilton09
