import Gravity.Section09HamiltonDirectForwardGuard
import Gravity.Section09HamiltonCenteredActualOverlap

/-! End-to-end forward assembly on one native atlas neighborhood. The
physical readout is defined at an actual selected chart representative;
the independent overlap theorem identifies all other active copies. -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1200
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9.RingMask
local notation "d" => originalMaterialSpacetimeDirections

variable {ι : Type*} {K : Set Coord}
variable {E Q A Y : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup Q] [Module ℝ Q] [UniformSpace Q]
  [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y]

def IsActiveForwardRepresentative (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K)
    (x : Coord) (C : NativeMaskChart O) (k : Lattice) : Prop :=
  C∈N.charts ∧ x-latticeVector k∈closedBall C.center C.bump.rOut ∧ atlasWeight O N C x≠0

theorem original_direct_forward_has_active_representative (O : ι→Set Coord)
    (N : FiniteNativeMaskAtlas O K) (x : Coord) (part : ∑ C∈N.charts,atlasWeight O N C x=1) :
    ∃ C k,IsActiveForwardRepresentative O N x C k := by
  classical
  have some : ∃ C∈N.charts,atlasWeight O N C x≠0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero h] at part
    exact zero_ne_one part
  obtain ⟨C,hC,act⟩ := some
  have H : x∈tsupport (atlasWeight O N C) := subset_tsupport _ (Function.mem_support.mpr act)
  obtain ⟨k,hk⟩ := closed_mask_support_inside_own_translates O N C H
  exact ⟨C,k,hC,hk,act⟩

def physicalForwardAtRepresentative (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K)
    (χ : PhysicalTargetWeight) (part : ∀ x,χ.value x≠0→∑ C∈N.charts,atlasWeight O N C x=1)
    (p : ChartParameters) (X₀ : MovingInput→MovingInput) (f : PackedForwardField)
    (x : TorusCover) : HamiltonPhysicalRow→ℝ :=
  if h : χ.value x≠0 then
    let k := Classical.choose (Classical.choose_spec
      (original_direct_forward_has_active_representative O N x (part x h)))
    encodeHamiltonPhysical (packedActualPhysicalPair p X₀ f (x-latticeVector k))
  else 0

theorem original_physical_forward_selected_agrees (O : ι→Set Coord)
    (N : FiniteNativeMaskAtlas O K) (χ : PhysicalTargetWeight)
    (part : ∀ x,χ.value x≠0→∑ C∈N.charts,atlasWeight O N C x=1)
    (p : ChartParameters) (X₀ : MovingInput→MovingInput) (f : PackedForwardField)
    (x : TorusCover) (h : χ.value x≠0)
    (overlap : ∀ C D k l,IsActiveForwardRepresentative O N x C k→IsActiveForwardRepresentative O N x D l→
      packedActualPhysicalPair p X₀ f (x-latticeVector k)=
        packedActualPhysicalPair p X₀ f (x-latticeVector l)) {C : NativeMaskChart O} {k : Lattice}
    (here : IsActiveForwardRepresentative O N x C k) :
    encodeHamiltonPhysical (packedActualPhysicalPair p X₀ f (x-latticeVector k)) =
      physicalForwardAtRepresentative O N χ part p X₀ f x := by
  let ex := original_direct_forward_has_active_representative O N x (part x h)
  let C₀ := Classical.choose ex
  let k₀ := Classical.choose (Classical.choose_spec ex)
  have H : IsActiveForwardRepresentative O N x C₀ k₀ := Classical.choose_spec (Classical.choose_spec ex)
  rw [physicalForwardAtRepresentative,dite_eq_left h]
  exact congrArg encodeHamiltonPhysical (overlap C C₀ k k₀ here H)

/-- One actual compact raw coefficient range is obtained for each active
chart on the same shrinking of the open current-field window. The output
is the concrete selected native physical pair with one exterior copy. -/
theorem original_actual_forward_tame_from_registered_compact_charts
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
    (χrep : ∀ x,χ.value x≠0→∃ k : Lattice,x-latticeVector k∈⋃ C∈N.charts,C.inner O)
    (p : ChartParameters) (X₀ : MovingInput→MovingInput) (r : E) (U : Set E)
    (uOpen : IsOpen U) (rU : r∈U)
    (S₀ D : Set MovingInput) (M : Set (MovingInput×MovingInput))
    (sOpen : IsOpen S₀) (dOpen : IsOpen D) (mOpen : IsOpen M)
    (basis : ContDiffOn ℝ ∞ X₀ S₀) (native : SmoothPhysicalProfileChart p D)
    (mark : ContDiffOn ℝ ∞ (movingActualMark p) M)
    (ref : ∀ C∈N.charts,∀ q∈closedBall C.center C.bump.rOut,
      hNormalizedSite q∈S₀ ∧ hNormalizedSite (packedNativeAxialCover (S.read r) q)∈S₀ ∧
      packedNativeImmersion X₀ (S.read r) (hNormalizedSite (packedNativeAxialCover (S.read r) q))∈D ∧
      actualMovingMarkJet (packedNativeImmersion X₀ (S.read r)) (d 3) (hNormalizedSite q)∈M)
    (R : NativeMaskChart O→E→MovingInput→CorrectionBackgroundProfile)
    (collar : NativeMaskChart O→Set MovingInput)
    (valid : ∀ b∈U,∀ C∈N.charts,(currentPackedForwardSite p X₀ (S.read b) (R C b)).Valid (collar C))
    (sites : ∀ b∈U,∀ C∈N.charts,∀ q∈closedBall C.center C.bump.rOut,
      hNormalizedSite q∈collar C ∧ hNormalizedSite (packedNativeAxialCover (S.read b) q)∈collar C)
    (centered : ∀ C∈N.charts,C.center∈normalizedRing)
    (reference : ∀ b∈U,∀ C∈N.charts,∀ q∈closedBall C.center C.bump.rOut,
      (∀ᶠ z in 𝓝 (hNormalizedSite q), X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z)) ∧
      (∀ᶠ z in 𝓝 (hNormalizedSite (packedNativeAxialCover (S.read b) q)),
        X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z))) :
    let part (x : TorusCover) (h : χ.value x≠0) :=
      original_direct_forward_periodic_partition_of_representative O N x (χrep x h)
    ∃ V : Set E,IsOpen V ∧ r∈V ∧ V⊆U ∧
      ∃ Φ : E→Y,SmoothTameOn S.grade Y₀.grade univ Φ ∧
      ∀ b∈V,∀ x,Y₀.read (Φ b) x=
        χ.value x • physicalForwardAtRepresentative O N χ part p X₀ (S.read b) x+
          (1-χ.value x) • packedForwardExteriorRead (S.read b x) := by
  classical
  intro part
  let C₀ := {C : NativeMaskChart O // C∈N.charts}
  let : Fintype C₀ := Finset.fintypeCoeSort N.charts
  let K₀ (C : C₀) : Set Coord := closedBall C.1.center C.1.bump.rOut
  let G := packedPhysicalForwardGuard X₀ S₀ D M
  have g := original_packed_physical_forward_guard_open X₀ S₀ D M sOpen dOpen mOpen basis
  have actualRef (C : C₀) : MapsTo (actualForwardParameter (S.read r)) (K₀ C) G := by
    intro q hq
    obtain ⟨q₀,q₁,a,b⟩ := ref C.1 C.2 q hq
    exact original_packed_physical_forward_guard_at_reference X₀ (S.read r) q
      S₀ D M q₀ q₁ basis sOpen (S.smooth r) a b
  obtain ⟨V,B,vOpen,rV,vU,BC,actual⟩ :=
    original_direct_forward_one_compact_parameter_window S r K₀ (fun _=>isCompact_closedBall _ _)
      (fun _=>G) (fun _=>g) actualRef uOpen rU
  let BC₀ (C : NativeMaskChart O) : Set (ForwardJetPair×TorusCover) :=
    if h : C∈N.charts then B ⟨C,h⟩ else ∅
  have align (C : NativeMaskChart O) (hC : C∈N.charts) : BC₀ C=B ⟨C,hC⟩ := dite_eq_left hC
  have eqLat : angularCoverTranslation=torusLattice angularLattice := by
    funext i
    by_cases h : i=3 <;> simp [angularCoverTranslation,torusLattice,angularLattice,h]
  have overlap (b : E) (hb : b∈U) (x : Coord) (C D : NativeMaskChart O) (k l : Lattice)
      (hk : IsActiveForwardRepresentative O N x C k) (hl : IsActiveForwardRepresentative O N x D l) :
      packedActualPhysicalPair p X₀ (S.read b) (x-latticeVector k)=
        packedActualPhysicalPair p X₀ (S.read b) (x-latticeVector l) := by
    have F : Function.Periodic (S.read b) angularCoverTranslation := by
      intro x; rw [eqLat]; exact S.periodic b x angularLattice
    obtain ⟨q,Q⟩ := sites b hb C hk.1 _ hk.2.1
    obtain ⟨r,T⟩ := sites b hb D hl.1 _ hl.2.1
    exact original_ring_centered_physical_overlap_from_two_valid_sites p X₀ (S.read b) (S.smooth b) F
      C D (centered C hk.1) (centered D hl.1) x k l hk.2.1 hl.2.1
      (R C b) (R D b) (collar C) (collar D) (valid b hb C hk.1) (valid b hb D hl.1)
      q Q r T (fun w h=>h.elim (reference b hb C hk.1 w) (reference b hb D hl.1 w))
  have bcompact (C : NativeMaskChart O) (hC : C∈N.charts) : IsCompact (BC₀ C) := by
    rw [align C hC]; exact (BC ⟨C,hC⟩).1
  have binside (C : NativeMaskChart O) (hC : C∈N.charts) : BC₀ C⊆G := by
    rw [align C hC]; exact (BC ⟨C,hC⟩).2
  have act (b : E) (hb : b∈V) (x : Coord) (hx : χ.value x≠0) (C : NativeMaskChart O)
      (hC : C∈N.charts) (k : Lattice) (hk : x-latticeVector k∈closedBall C.center C.bump.rOut)
      (w : atlasWeight O N C x≠0) :
      let q := x-latticeVector k
      packedForwardParameter (S.read b) q∈BC₀ C ∧
      hNormalizedSite q∈collar C ∧
      hNormalizedSite (packedNativeAxialCover (S.read b) q)∈collar C ∧
      encodeHamiltonPhysical (packedActualPhysicalPair p X₀ (S.read b) q) =
        physicalForwardAtRepresentative O N χ part p X₀ (S.read b) x := by
    let q := x-latticeVector k
    have a : actualForwardParameter (S.read b) q∈BC₀ C := by
      rw [align C hC]; exact actual b hb ⟨C,hC⟩ hk
    exact ⟨a,(sites b (vU hb) C hC q hk).1,(sites b (vU hb) C hC q hk).2,
      original_physical_forward_selected_agrees O N χ part p X₀ (S.read b) x hx
        (overlap b (vU hb) x) ⟨hC,hk,w⟩⟩
  refine ⟨V,vOpen,rV,vU,?_⟩
  exact original_direct_packed_physical_forward_tame S T A₀ Y₀ jet line comp pair chain finish compose
    superpose O N χ p X₀ V (fun b=>physicalForwardAtRepresentative O N χ part p X₀ (S.read b))
    BC₀ (fun _=>G) (fun _ _=>g) bcompact binside D M native mOpen mark
    (fun _ _ z hz=>(basis _ hz.1.1).contDiffAt (sOpen.mem_nhds hz.1.1))
    (fun _ _ z hz=>(basis _ hz.1.2).contDiffAt (sOpen.mem_nhds hz.1.2))
    (fun _ _ _ hz=>hz.2) R collar (fun b hb=>valid b (vU hb)) part act

#print axioms original_direct_forward_has_active_representative
#print axioms original_physical_forward_selected_agrees
#print axioms original_actual_forward_tame_from_registered_compact_charts
end SAQG.Sections.Gravity.Hamilton09
