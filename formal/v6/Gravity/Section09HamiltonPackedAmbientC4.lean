import Gravity.Section09HamiltonAmbientJetChain
import Gravity.Section09HamiltonDirectForwardPhysical
import Gravity.Section09MovingC4Topology

/-! Full ambient C⁴ readback for the same current packed immersion and
carried reference normals. The compact subset is of MovingInput itself,
not of the physical zero-offset slice. -/
noncomputable section
open Set Filter Function
open scoped Topology ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1200
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]

def packedAmbientRawInput (S : RealTorusCinf PackedSectionSlot E) (b : E)
    (q : MovingInput) : TorusCover×(PackedSectionSlot→ℝ) :=
  (packedNativeChart q,S.read b (packedNativeChart q))

theorem original_packed_ambient_raw_smooth (S : RealTorusCinf PackedSectionSlot E) (b : E) :
    ContDiff ℝ ∞ (packedAmbientRawInput S b) :=
  packedNativeChart.contDiff.prodMk ((S.smooth b).comp packedNativeChart.contDiff)

theorem original_packed_ambient_immersion_smoothOn (S : RealTorusCinf PackedSectionSlot E)
    (X₀ : MovingInput→MovingInput) {O : Set MovingInput} (X : ContDiffOn ℝ ∞ X₀ O) (b : E) :
    ContDiffOn ℝ ∞ (packedNativeImmersion X₀ (S.read b)) O :=
  X.add (original_native_unpack_field_smooth.comp (original_packed_ambient_raw_smooth S b)).contDiffOn

theorem original_packed_raw_CLM_jet_joint (S : RealTorusCinf PackedSectionSlot E)
    (K : Set MovingInput) (hK : IsCompact K) (n : ℕ) :
    Continuous (fun z : E×K=>iteratedFDeriv ℝ n (S.read z.1 ∘ packedNativeChart) (z.2 : MovingInput)) := by
  let J := packedNativeChart '' K
  have jK : IsCompact J := hK.image packedNativeChart.continuous
  let : CompactSpace J := isCompact_iff_compactSpace.mp jK
  let native : K→J := fun x=>⟨packedNativeChart x,⟨x,x.2,rfl⟩⟩
  have N : Continuous native :=
    (packedNativeChart.continuous.comp continuous_subtypeVal).subtype_mk _
  have Jc : Continuous (fun z : E×K=>S.jetOnCompact n J z.1) :=
    (S.continuous_jetOnCompact n J jK).comp continuous_fst
  have C : Continuous (fun z : E×K=>S.jetOnCompact n J z.1 (native z.2)) :=
    continuous_eval.comp (Jc.prodMk (N.comp continuous_snd))
  let pull : PeriodicDerivative PackedSectionSlot n →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin n=>MovingInput) (PackedSectionSlot→ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin n=>packedNativeChart)
  have R := pull.continuous.comp C
  convert R using 1
  funext z
  exact packedNativeChart.iteratedFDeriv_comp_right (S.smooth z.1) z.2 (by simp)

omit [AddCommGroup E] [Module ℝ E] in
private theorem fixed_ambient_jet_joint {K O : Set MovingInput} (hK : K⊆O) (hO : IsOpen O)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : MovingInput→F) (hX : ContDiffOn ℝ ∞ X O) (n : ℕ) :
    Continuous (fun z : E×K=>iteratedFDeriv ℝ n X (z.2 : MovingInput)) := by
  have c : Continuous (fun q : K=>iteratedFDeriv ℝ n X (q : MovingInput)) :=
    continuousOn_iff_continuous_domRestrict.mp
      ((ContinuousOn.continuousOn_iteratedFDeriv hX hO (by simp)).mono hK)
  exact c.comp continuous_snd

theorem original_packed_ambient_raw_full_jet_joint (S : RealTorusCinf PackedSectionSlot E)
    (K : Set MovingInput) (hK : IsCompact K) (n : ℕ) :
    Continuous (fun z : E×K=>iteratedFDeriv ℝ n (packedAmbientRawInput S z.1) (z.2 : MovingInput)) :=
  original_joint_iterated_deriv_product (fun _ : E=>packedNativeChart) (fun b=>S.read b ∘ packedNativeChart) n
    (fun _ _=>packedNativeChart.contDiff.contDiffAt)
    (fun b _=>((S.smooth b).comp packedNativeChart.contDiff).contDiffAt)
    (fixed_ambient_jet_joint (O:=Set.univ) (subset_univ K) isOpen_univ _ packedNativeChart.contDiff.contDiffOn n)
    (original_packed_raw_CLM_jet_joint S K hK n)

theorem original_packed_ambient_current_immersion_full_jet_joint
    (S : RealTorusCinf PackedSectionSlot E) (X₀ : MovingInput→MovingInput)
    {K O : Set MovingInput} (kc : IsCompact K) (hK : K⊆O) (hO : IsOpen O)
    (X : ContDiffOn ℝ ∞ X₀ O) (n : ℕ) :
    Continuous (fun z : E×K=>iteratedFDeriv ℝ n (packedNativeImmersion X₀ (S.read z.1)) (z.2 : MovingInput)) := by
  have G := original_joint_iterated_deriv_after_smooth_outer (K:=K)
    (packedAmbientRawInput S) nativeUnpackField original_native_unpack_field_smooth n
    (fun b _=>(original_packed_ambient_raw_smooth S b).contDiffAt)
    (fun m _=>original_packed_ambient_raw_full_jet_joint S K kc m)
  exact original_joint_iterated_deriv_add (fun _ : E=>X₀) (fun b=>nativeUnpackField ∘ packedAmbientRawInput S b) n
    (fun _ q=>(X _ (hK q.2)).contDiffAt (hO.mem_nhds (hK q.2)))
    (fun b _=>(original_native_unpack_field_smooth.comp (original_packed_ambient_raw_smooth S b)).contDiffAt)
    (fixed_ambient_jet_joint hK hO X₀ X n) G

/-- Genuine smoothly topologized ambient tensor observations of the
current packed immersion and the same fixed smooth carried normal frame. -/
theorem original_actual_packed_ambient_C4_observations
    (S : RealTorusCinf PackedSectionSlot E) (p : ChartParameters)
    (X₀ : MovingInput→MovingInput) (R₀ : MovingInput→CorrectionBackgroundProfile)
    {K O : Set MovingInput} (kc : IsCompact K) (hK : K⊆O) (hO : IsOpen O)
    (X : ContDiffOn ℝ ∞ X₀ O) (R : ContDiffOn ℝ ∞ R₀ O) (n : ℕ) :
    Continuous (fun b=>(currentPackedForwardSite p X₀ (S.read b) R₀).physicalFrechetObservation n hK hO
      (original_packed_ambient_immersion_smoothOn S X₀ X b) R) := by
  have T := original_joint_iterated_deriv_product (K:=K) (fun b=>packedNativeImmersion X₀ (S.read b))
    (fun _ : E=>R₀) n
    (fun b q=>((original_packed_ambient_immersion_smoothOn S X₀ X b) _ (hK q.2)).contDiffAt (hO.mem_nhds (hK q.2)))
    (fun _ q=>(R _ (hK q.2)).contDiffAt (hO.mem_nhds (hK q.2)))
    (original_packed_ambient_current_immersion_full_jet_joint S X₀ kc hK hO X n)
    (fixed_ambient_jet_joint hK hO R₀ R n)
  exact ContinuousMap.continuous_of_continuous_uncurry _ T

theorem original_actual_packed_ambient_fourth_jet_observation
    (S : RealTorusCinf PackedSectionSlot E) (p : ChartParameters)
    (X₀ : MovingInput→MovingInput) (R₀ : MovingInput→CorrectionBackgroundProfile)
    {K O : Set MovingInput} (kc : IsCompact K) (hK : K⊆O) (hO : IsOpen O)
    (X : ContDiffOn ℝ ∞ X₀ O) (R : ContDiffOn ℝ ∞ R₀ O) :
    Continuous (fun b=>(currentPackedForwardSite p X₀ (S.read b) R₀).physicalFourthJetOn hK hO
      (original_packed_ambient_immersion_smoothOn S X₀ X b) R) :=
  Site.original_actual_physical_jet_continuous_from_C4
    (fun b=>currentPackedForwardSite p X₀ (S.read b) R₀) originalMaterialSpacetimeDirections
    (fun _=>rfl) kc hK hO (original_packed_ambient_immersion_smoothOn S X₀ X) (fun _=>R)
    (fun n _=>original_actual_packed_ambient_C4_observations S p X₀ R₀ kc hK hO X R n)

#print axioms original_packed_raw_CLM_jet_joint
#print axioms original_packed_ambient_current_immersion_full_jet_joint
#print axioms original_actual_packed_ambient_C4_observations
#print axioms original_actual_packed_ambient_fourth_jet_observation
end SAQG.Sections.Gravity.Hamilton09
