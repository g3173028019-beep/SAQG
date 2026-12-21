import Gravity.Section09WholePhysicalRingReference
import Gravity.Section09ActualCorrectionCommonProfile

/-! Enter the literal supported raw profile guard from the registered
actual moving-C/G/M/density/curl reference, without restating or
re-expanding the already checked projection and curl calculation. -/
open Set Function Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_actual_moving_reference_enters_whole_guard
    {p : ChartParameters} {X : H→MovingInput} {R : H→CorrectionBackgroundProfile}
    {d : Fin 4→H} {O : Set H} {D E : Set MovingInput} {B : Set (MovingInput×MovingInput)}
    (A : ActualMovingProfileRegion p X R d O D)
    (hD : IsOpen D) (F : SmoothPhysicalProfileChart p D) (hB : IsOpen B)
    (intoDec : MapsTo X O E)
    (markSmooth : ContDiffOn ℝ ∞ (movingActualMark p) B)
    (markInto : MapsTo (actualMovingMarkJet X (d 3)) O B)
    (decoderRank : ∀ q∈O,(offsetDecodedMatrix p (X q)).det≠0)
    (axialRank : ∀ q∈O,actualMovingMarkAxialDet p X d q≠0) :
    MapsTo (actualCorrectionDirectionalJet d 4 (fun x=>(X x,R x))) O
      (ringWholeProfileGuard p D E B) :=
  original_same_physical_reference_enters_joint_jet_guard p X R d
    A.open_source hB A.X_smooth A.R_smooth (A.commonCurl hD F 0).1
    intoDec markSmooth markInto decoderRank axialRank

#print axioms original_actual_moving_reference_enters_whole_guard

end
end SAQG.Sections.Gravity.MaterialGramConnection
