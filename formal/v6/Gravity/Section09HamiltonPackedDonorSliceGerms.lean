import Gravity.Section09HamiltonPackedDonorRepresentatives

/-! Physical slice germ readback of the actual already periodized donor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
open Set Filter Metric
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
open SAQG.Sections.Gravity.QuietAnalyticChart
variable {F E : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]

namespace ValidPackedDonor

private theorem coverInverseContinuous (D : ValidPackedDonor) : Continuous D.Φ := by
  have H : Continuous hNormalizedSite :=
    spacetimeChart.symm.continuous.prodMk continuous_const
  have C := spacetimeChart.continuous.comp (continuous_fst.comp (D.smoothΦ.continuous.comp H))
  have E : spacetimeChart ∘ Prod.fst ∘ (hActualAxialMap D.Φ ∘ hNormalizedSite)=D.Φ := by
    funext y
    change spacetimeChart (hActualAxialMap D.Φ (hNormalizedSite y)).1=D.Φ y
    rw [original_Hamilton_normalized_moved_site]
    exact spacetimeChart.apply_symm_apply _
  rwa [E] at C

private theorem materialRows_normalized (D : ValidPackedDonor)
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F) (k : F) (y : TorusCover) :
    packedMaterialRead S (D.correction S T k) (hNormalizedSite y) =
      fun i=>D.raw T k y (.inl (.inl i)) := by
  funext i
  simp only [packedMaterialRead,packedNativeIndex,hNormalizedSite,spacetimeChart.apply_symm_apply,
    D.original_actual_packed_donor_correction]
  rfl

private theorem axialRows_normalized (D : ValidPackedDonor)
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F) (k : F) (y : TorusCover) :
    packedAxialRead S (D.correction S T k) (hNormalizedSite y) =
      fun i=>D.raw T k y (.inl (.inr i)) := by
  funext i
  simp only [packedAxialRead,packedNativeIndex,hNormalizedSite,spacetimeChart.apply_symm_apply,
    D.original_actual_packed_donor_correction]
  rfl

theorem original_periodic_donor_exterior_read_zero (D : ValidPackedDonor)
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F) (k : F) (q : MovingInput) :
    packedExteriorRead S (D.correction S T k) q=0 := by
  unfold packedExteriorRead
  rw [D.original_actual_packed_donor_correction]
  exact D.original_periodized_donor_exterior_zero T k (packedNativeIndex q)

theorem original_periodic_donor_padded_slice_germs
    (D : ValidPackedDonor) (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F) (k : F)
    (x : TorusCover) (deck : ∀ y j,D.Ψ (y+torusLattice j)=D.Ψ y+torusLattice j)
    (here : x∈ball D.center D.paddedRadius) :
    let r := D.correction S T k
    let W := D.W T k
    let ξ := D.ξ T k
    (packedMaterialRead S r =ᶠ[𝓝[hamiltonPhysicalSlice] (hNormalizedSite x)]
      (fun q=>packedMaterialTangent (packedNativeIndex q) (W q))) ∧
    (packedMaterialRead S r =ᶠ[𝓝[hamiltonPhysicalSlice] (hNormalizedSite (D.Ψ x))]
      (fun q=>packedMaterialTangent (packedNativeIndex q) (W q))) ∧
    (packedAxialRead S r =ᶠ[𝓝[hamiltonPhysicalSlice] (hNormalizedSite x)]
      (fun q=>packedAxialLinear (ξ (hActualAxialMap D.Ψ q)))) := by
  intro r W ξ
  have L : ∀ᶠ y in 𝓝 x,y∈ball D.center D.paddedRadius := isOpen_ball.mem_nhds here
  have N : ∀ᶠ y in 𝓝 (D.Ψ x),D.Φ y∈ball D.center D.paddedRadius := by
    have F := (D.coverInverseContinuous.continuousAt (x:=D.Ψ x)).tendsto
    rw [D.left x] at F
    exact F.eventually L
  refine ⟨original_hamilton_slice_germ_of_normalized _ _ x ?_,
    original_hamilton_slice_germ_of_normalized _ _ (D.Ψ x) ?_,
    original_hamilton_slice_germ_of_normalized _ _ x ?_⟩
  · filter_upwards [L] with y hy
    change packedMaterialRead S r (hNormalizedSite y)=packedMaterialTangent
      (packedNativeIndex (hNormalizedSite y)) (W (hNormalizedSite y))
    have E : packedNativeIndex (hNormalizedSite y)=y := spacetimeChart.apply_symm_apply y
    rw [D.materialRows_normalized S T k y,D.original_periodized_donor_padded_native_read T k y hy,E]
    rfl
  · filter_upwards [N] with y hy
    change packedMaterialRead S r (hNormalizedSite y)=packedMaterialTangent
      (packedNativeIndex (hNormalizedSite y)) (W (hNormalizedSite y))
    have E : packedNativeIndex (hNormalizedSite y)=y := spacetimeChart.apply_symm_apply y
    have M := D.original_periodized_donor_padded_moved_material T k (D.Φ y) deck hy
    rw [D.right y] at M
    rw [D.materialRows_normalized S T k y,E]
    exact M
  · filter_upwards [L] with y hy
    change packedAxialRead S r (hNormalizedSite y)=packedAxialLinear
      (ξ (hActualAxialMap D.Ψ (hNormalizedSite y)))
    rw [D.axialRows_normalized S T k y,D.original_periodized_donor_padded_native_read T k y hy,
      original_Hamilton_normalized_moved_site]
    rfl

theorem original_periodic_donor_off_translates_slice_germs
    (D : ValidPackedDonor) (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F) (k : F)
    (x : TorusCover) (deck : ∀ y j,D.Ψ (y+torusLattice j)=D.Ψ y+torusLattice j)
    (outside : x∉translates D.center (D.radius+D.slack)) :
    let r := D.correction S T k
    (packedMaterialRead S r =ᶠ[𝓝[hamiltonPhysicalSlice] (hNormalizedSite x)] 0) ∧
    (packedMaterialRead S r =ᶠ[𝓝[hamiltonPhysicalSlice] (hNormalizedSite (D.Ψ x))] 0) ∧
    (packedAxialRead S r =ᶠ[𝓝[hamiltonPhysicalSlice] (hNormalizedSite x)] 0) := by
  intro r
  have L : ∀ᶠ y in 𝓝 x,y∉translates D.center (D.radius+D.slack) :=
    (translates_isClosed D.center (D.radius+D.slack)).isOpen_compl.mem_nhds outside
  have N : ∀ᶠ y in 𝓝 (D.Ψ x),D.Φ y∉translates D.center (D.radius+D.slack) := by
    have F := (D.coverInverseContinuous.continuousAt (x:=D.Ψ x)).tendsto
    rw [D.left x] at F
    exact F.eventually L
  refine ⟨original_hamilton_slice_germ_of_normalized _ _ x ?_,
    original_hamilton_slice_germ_of_normalized _ _ (D.Ψ x) ?_,
    original_hamilton_slice_germ_of_normalized _ _ x ?_⟩
  · filter_upwards [L] with y hy
    change packedMaterialRead S r (hNormalizedSite y)=0
    rw [D.materialRows_normalized S T k y,(D.properties T k).2.2.2 y hy]
    rfl
  · filter_upwards [N] with y hy
    change packedMaterialRead S r (hNormalizedSite y)=0
    have M := D.original_periodized_donor_off_translates_moved_material T k (D.Φ y) deck hy
    rw [D.right y] at M
    rw [D.materialRows_normalized S T k y]
    exact M
  · filter_upwards [L] with y hy
    change packedAxialRead S r (hNormalizedSite y)=0
    rw [D.axialRows_normalized S T k y,(D.properties T k).2.2.2 y hy]
    rfl

#print axioms original_periodic_donor_exterior_read_zero
#print axioms original_periodic_donor_padded_slice_germs
#print axioms original_periodic_donor_off_translates_slice_germs
end ValidPackedDonor
end SAQG.Sections.Gravity.Hamilton09
