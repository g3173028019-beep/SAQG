import Gravity.Section09HamiltonSameSitesLift
import Gravity.Section09HamiltonRightApplication
import Gravity.Section09HamiltonDonorAtlasWeight
import Gravity.Section09HamiltonPackedAxialNormalization

/-! Single registered moving atlas, actual common inverse, original
fixed partition and physical donor fields, standard Hamilton
application and restriction to the original smaller tube. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Filter Metric
open scoped Topology BigOperators ContDiff
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialExterior
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9.RingMask

variable {ι E F A J M Z : Type*} {K : Set Coord}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup J] [Module ℝ J] [UniformSpace J]
  [AddCommGroup M] [Module ℝ M] [UniformSpace M]
  [AddCommGroup Z] [Module ℝ Z] [UniformSpace Z]

/-- The constructed forward map is tame on the full auxiliary space;
only its physical open chart is used by the Hamilton application. -/
theorem smoothTameOn_restrict_open_chart
    (p : ℕ→E→ℝ) (q : ℕ→F→ℝ) {U V : Set E} (oU : IsOpen U) (inside : U⊆V)
    {f : E→F} (tame : SmoothTameOn p q V f) : SmoothTameOn p q U f := by
  obtain ⟨d,base,c,j,b⟩ := tame
  have sub (k : ℕ) : U ×ˢ (univ : Set (Fin k→E)) ⊆ V ×ˢ univ :=
    fun _ hx=>⟨inside hx.1,hx.2⟩
  refine ⟨d,fun x hx=>base x (inside hx),fun k=>(c k).mono (sub k),
    fun k x hx=>j k x (inside hx),?_⟩
  intro k x hx
  obtain ⟨W,wo,wx,ws,r,loss,B⟩ := b k x (sub k hx)
  exact ⟨W∩(U×ˢuniv),wo.inter (oU.prod isOpen_univ),⟨wx,hx⟩,inter_subset_right,r,loss,
    fun m hm=>let ⟨C,hC,e⟩:=B m hm; ⟨C,hC,fun z hz=>e z hz.1⟩⟩

theorem original_section09_same_actual_atlas_finite_smooth_lift
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (A₀ : RealTorusCinf (Fin 4) A) (J₀ : RealTorusCinf (JetSlot (Fin 4)) J)
    (M₀ : RealTorusCinf HamiltonMetricRows M) (Z₀ : RealTorusCinf PreparedPackedRow Z)
    (std : OrdinaryPeriodicRightRules S T A₀ J₀ M₀ Z₀)
    (H : HamiltonIII113 S.graded T.graded)
    (classicalLinear : StandardBastianiLinearDifferential S.graded T.graded)
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (χ : PhysicalTargetWeight)
    (part : ∀ a,χ.value a≠0→∑ C∈N.charts,atlasWeight O N C a=1)
    (p : ChartParameters) (X₀ : MovingInput→MovingInput)
    (U : Set E) (oU : IsOpen U) (Fwd : E→F)
    (forward : SmoothTameOn S.grade T.grade univ Fwd)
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
    (ref : E) (href : ref∈U)
    (fixed : StandardFixedElevenTargetMultiplication T.graded T)
    (smaller : Set TorusCover) (one : ∀ q∈smaller,χ.value q=1)
    (inner : smaller⊆⋃ C∈N.charts,C.inner O) :
    ∀ᶠ wanted in 𝓝 (Fwd ref),∃ x∈U,∀ q∈smaller,
      packedActualPhysicalPair p X₀ (S.read x) q=decodePhysicalTargetField T wanted q := by
  have sameW (a : E) (ha : a∈U) (i : N.charts) :
      (D a i).originalPeriodicDonorWeight=atlasPhysicalTargetWeight O N i.1 :=
    (D a i).original_donor_weight_is_exact_atlas_of_native_slice O N i.1 (weight a ha i)
  have sameCoord (a : E) (ha : a∈U) (i : N.charts) :
      actualPackedCoordinates S id a=hActualAxialMap (D a i).Ψ := by
    rw [sameΨ a ha i]
    exact (original_common_packed_axial_native_forward_is_true S A₀ a).symm
  have joint (i : N.charts) : SmoothTameOn (productGrade S.grade T.grade) S.grade
      (U×ˢuniv) (fun z : E×F=>(D z.1 i).correction S T z.2) :=
    original_actual_joint_tame_right_correction_from_native_window S T A₀ J₀ M₀ Z₀ std
      (atlasPhysicalTargetWeight O N i.1) U oU smallAxial (fun a=>D a i) n
      (dom i) (oDom i) (G i) (smoothG i) (base i) (baseC i) i.1.center (radius i) (small i) (inside i)
      (fun a ha=>sameΨ a ha i) (fun a ha=>sameΦ a ha i)
      (fun a ha=>sameD a ha i) (fun a ha=>dual a ha i)
      (fun a ha=>sameCenter a ha i) (fun a ha=>sameW a ha i)
      (fun a ha x hx=>activeWithin a ha i x hx) (positive i)
  exact original_same_sites_packed_Hamilton_finite_lift S T H classicalLinear O N χ part p X₀ U oU
    Fwd (smoothTameOn_restrict_open_chart S.grade T.grade oU (subset_univ _) forward)
    read centered R collar valid sites activeRef D sameP sameD dual sameX sameCoord weight
    padCenter padRadius padProfile padCollar padValid padSites padRef joint std.state ref href fixed
    smaller one inner

#print axioms original_section09_same_actual_atlas_finite_smooth_lift
end SAQG.Sections.Gravity.Hamilton09
