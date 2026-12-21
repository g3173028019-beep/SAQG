import Gravity.Section09HamiltonDirectPackedSmooth

/-! The constructed direct tame map equals the source's physical filled
forward operator on the common active reference neighborhood. Native
agreement in overlapping charts is at the true transported sites. -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 1200
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialExterior
open SAQG.Sections.Gravity.Smooth9.RingMask
local notation "d" => originalMaterialSpacetimeDirections

def currentPackedForwardSite (p : ChartParameters) (X₀ : MovingInput→MovingInput)
    (f : PackedForwardField) (R : MovingInput→CorrectionBackgroundProfile) : Site MovingInput :=
  ⟨p,packedNativeImmersion X₀ f,R,d⟩

def packedActualPhysicalPair (p : ChartParameters) (X₀ : MovingInput→MovingInput)
    (f : PackedForwardField) (x : TorusCover) : MaterialSmallMatrix×ℝ :=
  actualHamiltonPhysicalOutput p (packedNativeImmersion X₀ f) (hActualAxialMap (packedNativeAxialCover f))
    (hNormalizedSite x)

def packedForwardParameter (f : PackedForwardField) (x : TorusCover) : ForwardJetPair×TorusCover :=
  ((actualFirstJet f x,actualFirstJet f (packedNativeAxialCover f x)),x)

theorem original_direct_packed_local_coefficient_exact
    (p : ChartParameters) (X₀ : MovingInput→MovingInput)
    (f : PackedForwardField) (R : MovingInput→CorrectionBackgroundProfile) (x : TorusCover)
    {O : Set MovingInput} (reg : (currentPackedForwardSite p X₀ f R).Valid O)
    (base : hNormalizedSite x∈O)
    (moved : hNormalizedSite (packedNativeAxialCover f x)∈O)
    (s₀ : DifferentiableAt ℝ X₀ (hNormalizedSite x))
    (s₁ : DifferentiableAt ℝ X₀ (hNormalizedSite (packedNativeAxialCover f x)))
    (f₀ : DifferentiableAt ℝ f x) (f₁ : DifferentiableAt ℝ f (packedNativeAxialCover f x)) :
    packedLocalInteriorKernel p X₀ (packedForwardParameter f x) =
      encodeHamiltonPhysical (packedActualPhysicalPair p X₀ f x) := by
  funext r
  unfold packedLocalInteriorKernel packedForwardParameter
  rw [original_actual_packed_forward_table X₀ (fun _=>1) f x s₀ s₁ f₀ f₁]
  let ψ := hActualAxialMap (packedNativeAxialCover f)
  have s : ψ (hNormalizedSite x)∈O := by
    simpa only [ψ,original_Hamilton_normalized_moved_site] using moved
  have G := original_actual_forward_uses_same_valid_native_sites
    (currentPackedForwardSite p X₀ f R) rfl reg ψ ((fun _ : TorusCover=>1) ∘ packedNativeChart)
    (fun q=>(packedExteriorFields f q).1) (fun q=>(packedExteriorFields f q).2)
    base s (physicalOutputRow r)
  apply G.2.trans
  simp only [filledOutput, Function.comp_apply, one_smul, sub_self, zero_smul, add_zero]
  rfl

variable {ι : Type*} {K : Set Coord}
variable {E Q A Y : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup Q] [Module ℝ Q] [UniformSpace Q]
  [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y]

/-- Ordinary openness and compact physical chart inputs, not an assumed
tame operator or independently supplied derivative. The sole gluing
hypothesis is equality of the genuine tensor/mark rows after the
physical transition map on active native representatives. -/
theorem original_direct_packed_physical_forward_tame
    (S : RealTorusCinf PackedSectionSlot E) (T : RealTorusCinf (JetSlot PackedSectionSlot) Q)
    (A₀ : RealTorusCinf (Fin 4) A) (Y₀ : RealTorusCinf HamiltonPhysicalRow Y)
    (jet : StandardPeriodicFirstJet S T) (line : StandardLinearTorusRoute S A₀)
    (comp : StandardDeckComposition T A₀)
    (pair : StandardTamePair S.grade T.grade A₀.grade)
    (chain : StandardTameChain S.grade (productGrade T.grade A₀.grade) T.grade)
    (finish : StandardTamePair S.grade T.grade T.grade)
    (compose : StandardTameChain S.grade (productGrade T.grade T.grade) Y₀.grade)
    (superpose : StandardPeriodicBasePairSuperposition T Y₀)
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (χ : PhysicalTargetWeight)
    (p : ChartParameters) (X₀ : MovingInput→MovingInput) (U : Set E)
    (P : E→TorusCover→HamiltonPhysicalRow→ℝ)
    (B G : NativeMaskChart O→Set (ForwardJetPair×TorusCover))
    (Gopen : ∀ C∈N.charts,IsOpen (G C)) (compact : ∀ C∈N.charts,IsCompact (B C))
    (inside : ∀ C∈N.charts,B C⊆G C)
    (D : Set MovingInput) (M : Set (MovingInput×MovingInput))
    (native : SmoothPhysicalProfileChart p D) (mOpen : IsOpen M)
    (mark : ContDiffOn ℝ ∞ (movingActualMark p) M)
    (X : ∀ C∈N.charts,∀ z∈G C, ContDiffAt ℝ ∞ X₀ (hNormalizedSite z.2))
    (Z : ∀ C∈N.charts,∀ z∈G C, ContDiffAt ℝ ∞ X₀ (hNormalizedSite (packedMoveAt z.1.1 z.2)))
    (domain : ∀ C∈N.charts,∀ z∈G C,
      packedNativeForwardTable X₀ (fun _=>1) z.1.1 z.1.2 z.2∈hForwardDomain D M)
    (R : NativeMaskChart O→E→MovingInput→CorrectionBackgroundProfile)
    (collar : NativeMaskChart O→Set MovingInput)
    (valid : ∀ b∈U,∀ C∈N.charts,(currentPackedForwardSite p X₀ (S.read b) (R C b)).Valid (collar C))
    (partition : ∀ x,χ.value x≠0→∑ C∈N.charts,atlasWeight O N C x=1)
    (active : ∀ b∈U,∀ x,χ.value x≠0→∀ C∈N.charts,∀ k : Lattice,
      x-latticeVector k∈closedBall C.center C.bump.rOut→atlasWeight O N C x≠0→
        let q := x-latticeVector k
        packedForwardParameter (S.read b) q∈B C ∧
        hNormalizedSite q∈collar C ∧
        hNormalizedSite (packedNativeAxialCover (S.read b) q)∈collar C ∧
        encodeHamiltonPhysical (packedActualPhysicalPair p X₀ (S.read b) q)=P b x) :
    ∃ Φ : E→Y, SmoothTameOn S.grade Y₀.grade univ Φ ∧
      ∀ b∈U,∀ x,Y₀.read (Φ b) x=χ.value x • P b x+(1-χ.value x) •
        packedForwardExteriorRead (S.read b x) := by
  classical
  have ex (C : NativeMaskChart O) :
      ∃ F : ForwardAtlasKernel, ContDiff ℝ ∞ F ∧
        (C∈N.charts→EqOn F (packedLocalInteriorKernel p X₀) (B C)) := by
    by_cases hC : C∈N.charts
    · obtain ⟨F,Fs,Fe⟩ := original_packed_native_forward_extension_on_real_compact p X₀
        (G C) (B C) (Gopen C hC) (compact C hC) (inside C hC) D M native mOpen mark
        (X C hC) (Z C hC) (domain C hC)
      exact ⟨F,Fs,fun _=>Fe⟩
    · exact ⟨fun _=>0,contDiff_const,fun h=>False.elim (hC h)⟩
  choose F Fs Fe using ex
  obtain ⟨Φ,Φt,Φr⟩ := original_direct_periodic_filled_forward_tame S T A₀ Y₀
    packedForwardAxisRead jet line comp pair chain finish compose superpose O N χ F (fun C _=>Fs C)
  refine ⟨Φ,Φt,fun b hb x=>?_⟩
  rw [Φr]
  apply original_periodic_filled_forward_readback O N χ F _ x (P b x) (partition x)
  intro any C hC k hk w
  let q := x-latticeVector k
  obtain ⟨cap,base,moved,Pq⟩ := active b hb x any C hC k hk w
  have fx : S.read b (q+torusLattice k)=S.read b q := S.periodic b q k
  have xq : q+torusLattice k=x := sub_add_cancel _ _
  have ψq : packedNativeAxialCover (S.read b) x=
      packedNativeAxialCover (S.read b) q+torusLattice k := by
    rw [←xq]
    unfold packedNativeAxialCover
    rw [fx]
    abel
  have h0 : actualFirstJet (S.read b) x=actualFirstJet (S.read b) q :=
    (congrArg (actualFirstJet (S.read b)) xq.symm).trans
      (periodicFirstJet_deck (S.read b) (S.periodic b) q k)
  have h1 : actualFirstJet (S.read b) (packedNativeAxialCover (S.read b) x)=
      actualFirstJet (S.read b) (packedNativeAxialCover (S.read b) q) :=
    (congrArg (actualFirstJet (S.read b)) ψq).trans
      (periodicFirstJet_deck (S.read b) (S.periodic b) _ k)
  have E : ((actualFirstJet (S.read b) x,
      actualFirstJet (S.read b) (x+packedForwardAxisRead (S.read b x))),q)=
      packedForwardParameter (S.read b) q :=
    Prod.ext (Prod.ext h0 h1) rfl
  rw [E,Fe C hC cap]
  have g := inside C hC cap
  exact (original_direct_packed_local_coefficient_exact p X₀ (S.read b) (R C b) q
    (valid b hb C hC) base moved ((X C hC _ g).differentiableAt (by simp))
    ((Z C hC _ g).differentiableAt (by simp))
    ((S.smooth b).contDiffAt.differentiableAt (by simp)) ((S.smooth b).contDiffAt.differentiableAt (by simp))).trans Pq

#print axioms original_direct_packed_local_coefficient_exact
#print axioms original_direct_packed_physical_forward_tame
end SAQG.Sections.Gravity.Hamilton09
