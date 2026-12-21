import Gravity.Section09HamiltonDirectForwardMatchedAtlas

/-! On the original inner tube the zero lattice representative is an
actual active native point. At χ=1 the proved filled map reads exactly
the unfilled physical metric/mark of that current history. -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9.RingMask

variable {ι : Type*} {K : Set Coord}

theorem original_inner_point_has_zero_native_representative (O : ι→Set Coord)
    (N : FiniteNativeMaskAtlas O K) (x : Coord) (inner : x∈⋃ C∈N.charts,C.inner O) :
    ∃ C,IsActiveForwardRepresentative O N x C (0:Lattice) := by
  obtain ⟨C,hC,hx⟩ := mem_iUnion₂.mp inner
  have A : x∈closedBall C.center C.bump.rOut :=
    mem_closedBall.mpr ((mem_ball.mp hx).le.trans C.bump.rIn_lt_rOut.le)
  have B : C.periodicBump O x=1 := periodicBump_one_of_inner O C x hx
  refine ⟨C,hC,by simpa only [latticeVector_zero,sub_zero] using A,?_⟩
  unfold atlasWeight
  rw [B]
  exact div_ne_zero one_ne_zero (atlasDenom_pos O N x).ne'

theorem original_actual_forward_readback_on_smaller_native_tube
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K)
    (χ : PhysicalTargetWeight) (part : ∀ x,χ.value x≠0→∑ C∈N.charts,atlasWeight O N C x=1)
    (p : ChartParameters) (X₀ : MovingInput→MovingInput) (f : PackedForwardField)
    (x : Coord) (one : χ.value x=1) (inner : x∈⋃ C∈N.charts,C.inner O)
    (centered : ∀ C∈N.charts,C.center∈normalizedRing)
    (per : Function.Periodic f angularCoverTranslation) (sf : ContDiff ℝ ∞ f)
    (R : NativeMaskChart O→MovingInput→CorrectionBackgroundProfile)
    (collar : NativeMaskChart O→Set MovingInput)
    (valid : ∀ C∈N.charts,(currentPackedForwardSite p X₀ f (R C)).Valid (collar C))
    (sites : ∀ C∈N.charts,∀ q∈closedBall C.center C.bump.rOut,
      hNormalizedSite q∈collar C ∧ hNormalizedSite (packedNativeAxialCover f q)∈collar C)
    (reference : ∀ C∈N.charts,∀ q∈closedBall C.center C.bump.rOut,
      (∀ᶠ z in 𝓝 (hNormalizedSite q), X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z)) ∧
      (∀ᶠ z in 𝓝 (hNormalizedSite (packedNativeAxialCover f q)),
        X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z)))
    (out : HamiltonPhysicalRow→ℝ)
    (read : out=χ.value x • physicalForwardAtRepresentative O N χ part p X₀ f x+
      (1-χ.value x) • packedForwardExteriorRead (f x)) :
    out=encodeHamiltonPhysical (packedActualPhysicalPair p X₀ f x) := by
  have hx : χ.value x≠0 := one ▸ one_ne_zero
  obtain ⟨C,hC⟩ := original_inner_point_has_zero_native_representative O N x inner
  have V := original_physical_forward_selected_agrees O N χ part p X₀ f x hx
    (fun C D k l hk hl=>by
      obtain ⟨c₀,c₁⟩ := sites C hk.1 _ hk.2.1
      obtain ⟨d₀,d₁⟩ := sites D hl.1 _ hl.2.1
      exact original_ring_centered_physical_overlap_from_two_valid_sites p X₀ f sf per
        C D (centered C hk.1) (centered D hl.1) x k l hk.2.1 hl.2.1
        (R C) (R D) (collar C) (collar D) (valid C hk.1) (valid D hl.1)
        c₀ c₁ d₀ d₁ (fun w h=>h.elim (reference C hk.1 w) (reference D hl.1 w))) hC
  rw [one,one_smul,sub_self,zero_smul,add_zero] at read
  simpa only [latticeVector_zero,sub_zero] using read.trans V.symm

#print axioms original_inner_point_has_zero_native_representative
#print axioms original_actual_forward_readback_on_smaller_native_tube
end SAQG.Sections.Gravity.Hamilton09
