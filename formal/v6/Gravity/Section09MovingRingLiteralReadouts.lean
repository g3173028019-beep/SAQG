import Gravity.Section09WholePhysicalRingProfileGuard

/-! Same whole-ring neighborhood for the actual moving profile over H.
The test coordinates are reconstructed from the fourth jet, including
the true composed G/M/C and density curl. An ambient fixed-direction
decoder is not substituted for the moving X derivatives. -/
open Set Filter Function Metric Matrix UnitAddTorus
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 1200
set_option linter.unusedSectionVars false
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark
  profileOuterGram correctionProfileCOuter profileOuterNine offsetDecodedMatrix profileTargetBase
  correctionProfileCurlDenOuter correctionNativeAxialDenOuter ringProfileSecond ringProfileNativeSecond
  correctionProfileCurlOuter

def movingRingLiteralDenominator (p : ChartParameters) (a : ProfileJet4) : Fin 6→ℝ :=
  let u := ringProfileSecond a
  ![(profileOuterGram p u).det,(correctionProfileCOuter p u).det,
    (profileOuterNine p u).det,(offsetDecodedMatrix p (profileTargetBase u)).det,
    correctionProfileCurlDenOuter p a, correctionNativeAxialDenOuter p (ringProfileNativeSecond a)]

private theorem six_real_nonzero (a b c d e f : ℝ)
    (a0 : a≠0) (b0 : b≠0) (c0 : c≠0) (d0 : d≠0) (e0 : e≠0) (f0 : f≠0)
    (j : Fin 6) : ![a,b,c,d,e,f] j≠0 := by
  fin_cases j
  · exact a0
  · exact b0
  · exact c0
  · exact d0
  · exact e0
  · exact f0

theorem original_moving_ring_literal_denominator_nonzero
    (p : ChartParameters) (D E : Set MovingInput) (B : Set (MovingInput×MovingInput))
    (a : ProfileJet4) (ha : a∈ringWholeProfileGuard p D E B) (j : Fin 6) :
    movingRingLiteralDenominator p a j≠0 := by
  obtain ⟨c,_,curl,_,dec,_,ax⟩ := original_ring_guard_all_literal_atoms p D E B a ha
  unfold movingRingLiteralDenominator
  exact six_real_nonzero _ _ _ _ _ _ c.1.1.2 c.2 c.1.2 dec curl.2 ax j

theorem original_moving_ring_literal_curl_nonneg (p : ChartParameters) (a : ProfileJet4) :
    0≤movingRingLiteralDenominator p a 4 := by
  change 0≤correctionProfileCurlDenOuter p a
  unfold correctionProfileCurlDenOuter
  exact Finset.sum_nonneg (fun _ _=>sq_nonneg _)

#print axioms original_moving_ring_literal_denominator_nonzero
#print axioms original_moving_ring_literal_curl_nonneg
end
end SAQG.Sections.Gravity.MaterialGramConnection
