import Gravity.Section09WholePhysicalRingLowWindow
import Gravity.Section09ActualCorrectionProfileCoreRegister
import Gravity.Section09ActualCorrectionMarkAtomic
import Gravity.MaterialActualTameNativeDecode

/-! Literal fourth-jet state domain used by every regular ring atom.
The native mark reads the *same* X jet projected from the moving
profile, and the target, decoder, curl and axial gates remain separate. -/
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 1200

def ringProfileSecond (a : ProfileJet4) : ProfileJet2 :=
  correctionJetValue (correctionJetValue a)

def ringProfileNativeSecond (a : ProfileJet4) : CorrectionJet MovingInput 2 :=
  correctionProfileXJet (ringProfileSecond a)

def ringNativeMarkSeed (a : ProfileJet4) : MovingInput×MovingInput :=
  correctionNativeMarkSeed (correctionJetValue (ringProfileNativeSecond a))

def ringDecoderOpen (p : ChartParameters) (E : Set MovingInput) : Set MovingInput :=
  E ∩ (fun x=>(offsetDecodedMatrix p x).det) ⁻¹' ({0}ᶜ : Set ℝ)

def ringProfileMarkOpen (p : ChartParameters) (D : Set (MovingInput×MovingInput)) :
    Set ProfileJet4 :=
  (ringNativeMarkSeed ⁻¹' D) ∩
    (correctionNativeAxialDenOuter p ∘ ringProfileNativeSecond) ⁻¹' ({0}ᶜ : Set ℝ)

def ringWholeProfileGuard (p : ChartParameters) (D E : Set MovingInput)
    (B : Set (MovingInput×MovingInput)) : Set ProfileJet4 :=
  (profileOpenRatio p D ∩ (profileTargetBase ∘ ringProfileSecond) ⁻¹' ringDecoderOpen p E)
    ∩ ringProfileMarkOpen p B

theorem ring_profile_second_is_smooth : ContDiff ℝ ∞ ringProfileSecond :=
  (correction_jet_value_smooth (E:=CorrectionProfileBase) 2).comp
    (correction_jet_value_smooth (E:=CorrectionProfileBase) 3)

theorem ring_profile_native_second_is_smooth : ContDiff ℝ ∞ ringProfileNativeSecond :=
  (correction_profile_x_jet_smooth 2).comp ring_profile_second_is_smooth

theorem ring_native_mark_seed_is_smooth : ContDiff ℝ ∞ ringNativeMarkSeed :=
  correction_native_mark_seed_smooth.comp
    ((correction_jet_value_smooth (E:=MovingInput) 1).comp ring_profile_native_second_is_smooth)

private theorem ring_profile_target_is_smooth :
    ContDiff ℝ ∞ (profileTargetBase ∘ ringProfileSecond) := by
  have Base : ContDiff ℝ ∞ (correctionNativeBase (r:=1)) :=
    contDiff_apply ℝ (fun _ : Fin 1→Fin 5=>MovingInput) (fun _=>0)
  exact Base.comp ((correction_jet_value_smooth 1).comp ring_profile_native_second_is_smooth)

theorem original_ring_whole_profile_guard_open
    (p : ChartParameters) (D E : Set MovingInput) (B : Set (MovingInput×MovingInput))
    (Do : IsOpen D) (Eo : IsOpen E) (Bo : IsOpen B)
    (native : ∀ q∈D,MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (decode : ∀ q∈E,AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (mark : ContDiffOn ℝ ∞ (movingActualMark p) B) :
    IsOpen (ringWholeProfileGuard p D E B) := by
  have C := (original_profile_curl_ratio_regular_open_and_smooth p D Do native 0).1
  have decC : ContinuousOn (fun x=>(offsetDecodedMatrix p x).det) E := fun q hq=>
    (original_actual_decoder_matrix_smooth p q (decode q hq)).det.continuousAt.continuousWithinAt
  have decO : IsOpen (ringDecoderOpen p E) :=
    decC.isOpen_inter_preimage Eo isClosed_singleton.isOpen_compl
  have markO : IsOpen (ringNativeMarkSeed ⁻¹' B) := Bo.preimage ring_native_mark_seed_is_smooth.continuous
  have markC : ContinuousOn (correctionNativeAxialDenOuter p ∘ ringProfileNativeSecond)
      (ringNativeMarkSeed ⁻¹' B) := by
    intro a ha
    have M := (mark _ ha).contDiffAt (Bo.mem_nhds ha)
    exact ((original_native_axial_det_outer_smooth p (ringProfileNativeSecond a) M).comp
      a ring_profile_native_second_is_smooth.contDiffAt).continuousAt.continuousWithinAt
  exact (C.inter (decO.preimage ring_profile_target_is_smooth.continuous)).inter
    (markC.isOpen_inter_preimage markO isClosed_singleton.isOpen_compl)

theorem original_ring_guard_all_literal_atoms
    (p : ChartParameters) (D E : Set MovingInput) (B : Set (MovingInput×MovingInput))
    (a : ProfileJet4) (h : a∈ringWholeProfileGuard p D E B) :
    ringProfileSecond a∈profileOpenC p D ∧
    correctionJetValue a∈profileOpenOmega p D ∧ a∈profileOpenRatio p D ∧
    profileTargetBase (ringProfileSecond a)∈E ∧
    (offsetDecodedMatrix p (profileTargetBase (ringProfileSecond a))).det≠0 ∧
    ringNativeMarkSeed a∈B ∧ correctionNativeAxialDenOuter p (ringProfileNativeSecond a)≠0 :=
  ⟨h.1.1.1,h.1.1.1,h.1.1,h.1.2.1,h.1.2.2,h.2.1,h.2.2⟩

theorem original_ring_guard_raw_preimage_open
    {J : Type*} [Fintype J] (p : ChartParameters) (D E : Set MovingInput)
    (B : Set (MovingInput×MovingInput)) (U : Set (J→ℝ))
    (decode : (J→ℝ)→ProfileJet4) (c : ContinuousOn decode U) (Uo : IsOpen U)
    (guardOpen : IsOpen (ringWholeProfileGuard p D E B)) :
    IsOpen (U ∩ decode ⁻¹' ringWholeProfileGuard p D E B) :=
  c.isOpen_inter_preimage Uo guardOpen

#print axioms original_ring_whole_profile_guard_open
#print axioms original_ring_guard_all_literal_atoms
#print axioms original_ring_guard_raw_preimage_open

end
end SAQG.Sections.Gravity.MaterialGramConnection
