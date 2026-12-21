import Gravity.Section09WholePhysicalRingProfileGuard

/-! At the analytic reference, membership of the joint coefficient
domain follows from the exact compact-ring physical readouts, not an
abstract admissibility parameter imposed outside the mask. -/
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 1200

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark
  correctionProfileXJet correctionProfileCurlDenOuter actualMovingMarkAxialDet

theorem original_same_physical_reference_enters_joint_jet_guard
    (p : ChartParameters) (X : H→MovingInput) (R : H→CorrectionBackgroundProfile)
    (d : Fin 4→H) {O : Set H} {D E : Set MovingInput}
    {B : Set (MovingInput×MovingInput)}
    (hO : IsOpen O) (Bo : IsOpen B)
    (sX : ContDiffOn ℝ ∞ X O) (sR : ContDiffOn ℝ ∞ R O)
    (profile : MapsTo (actualCorrectionDirectionalJet d 4 (fun x=>(X x,R x))) O
      (profileOpenRatio p D))
    (intoDec : MapsTo X O E)
    (markSmooth : ContDiffOn ℝ ∞ (movingActualMark p) B)
    (markInto : MapsTo (actualMovingMarkJet X (d 3)) O B)
    (decoderRank : ∀ q∈O,(offsetDecodedMatrix p (X q)).det≠0)
    (axialRank : ∀ q∈O,actualMovingMarkAxialDet p X d q≠0) :
    MapsTo (actualCorrectionDirectionalJet d 4 (fun x=>(X x,R x))) O
      (ringWholeProfileGuard p D E B) := by
  intro q hq
  let Y := fun x=>(X x,R x)
  let A := actualCorrectionDirectionalJet d 4 Y q
  have v2 : ringProfileSecond A=actualCorrectionDirectionalJet d 2 Y q := by
    unfold ringProfileSecond A
    rw [original_actual_directional_jet_value,original_actual_directional_jet_value]
  have X2 : ringProfileNativeSecond A=actualCorrectionDirectionalJet d 2 X q := by
    unfold ringProfileNativeSecond
    rw [v2]
    unfold correctionProfileXJet
    exact (original_actual_background_profile_is_same_jet d X R 2 hO sX sR hq).1
  have target : profileTargetBase (ringProfileSecond A)=X q := by
    change correctionNativeBase (correctionJetValue (ringProfileNativeSecond A))=X q
    rw [X2,original_actual_directional_jet_value]
    rfl
  have markRef : ringNativeMarkSeed A = actualMovingMarkJet X (d 3) q := by
    unfold ringNativeMarkSeed
    rw [X2,original_actual_directional_jet_value,correction_native_mark_seed_exact]
  have Mark := (markSmooth _ (markInto hq)).contDiffAt (Bo.mem_nhds (markInto hq))
  have MarkRank : correctionNativeAxialDenOuter p (ringProfileNativeSecond A)≠0 := by
    rw [X2,(original_native_axial_factor_outer_exact p X d hO sX hq Mark 0).1]
    exact axialRank q hq
  have dec : profileTargetBase (ringProfileSecond A)∈ringDecoderOpen p E := by
    rw [target]
    exact ⟨intoDec hq,decoderRank q hq⟩
  have mark : A∈ringProfileMarkOpen p B := ⟨by
    change ringNativeMarkSeed A∈B
    rw [markRef]
    exact markInto hq,MarkRank⟩
  exact ⟨⟨profile hq,dec⟩,mark⟩

#print axioms original_same_physical_reference_enters_joint_jet_guard

end
end SAQG.Sections.Gravity.MaterialGramConnection
