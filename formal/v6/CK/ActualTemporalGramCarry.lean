import CK.HistoryTargetPullback
import CK.ActualTemporalFourthJet
/-! The actual temporal CK inverse supplies the intrinsic pullback
Gram acceleration rows of the evolving history, not just abstract
finite row identities. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

private theorem mixed_native_partial_is_frechet_second
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {X : TX P→MovingInput} {q : TX P} (H : AnalyticAt ℝ X q) (u v : TX P) :
    readPartial (readPartial X v) u q=fderiv ℝ (fderiv ℝ X) q u v := by
  let A : (TX P→L[ℝ]MovingInput)→L[ℝ]MovingInput:=ContinuousLinearMap.apply ℝ MovingInput v
  have J := (A.hasFDerivAt.comp q H.fderiv.differentiableAt.hasFDerivAt).fderiv
  exact congrArg (fun M : TX P→L[ℝ]MovingInput=>M u) J

theorem actual_native_history_second_form
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (p : ChartParameters) {X : TX P→MovingInput} {q : TX P} (u v : TX P)
    (H : AnalyticAt ℝ X q)
    (A : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X q)) :
    secondForm (movingLaboratory p ∘ X) (movingU p ∘ X) (movingInv p ∘ X) u v q=
      actualChartLowerSecond p (X q) (readPartial X u q) (readPartial X v q)
        (readPartial (readPartial X v) u q) := by
  rw [mixed_native_partial_is_frechet_second H u v]
  exact target_second_form_of_actual_history_pullback u v H A

theorem actual_temporal_CK_transports_all_ten_gram_rows
    (p : ChartParameters) (g : TX StageSpace→CKForcing) (N : TX StageSpace→Tangent)
    (X : TX StageSpace→MovingInput) (q : TX StageSpace) (u : Fin 3→StageSpace)
    (H : AnalyticAt ℝ X q)
    (A : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X q))
    (D : (offsetDecodedMatrix p (X q)).det≠0)
    (Ndet : (analyticCKMatrix p (actualTemporalLowerJet u X q) (N q)).det≠0)
    (P : CKSecondOrderAt u (actualTemporalCkRhs p g N) X q) :
    let G:=movingLaboratory p ∘ X
    let U:=movingU p ∘ X
    let C:=movingInv p ∘ X
    let d:=fun i=>transverseAxis (u i)
    accelerationGramRows p.κ G U C q evolutionAxis d (secondForm G U C evolutionAxis evolutionAxis q) =
      lowerGramRight p (actualTemporalLowerJet u X q) (g q) := by
  intro G U C d
  let j:=actualTemporalLowerJet u X q
  let v:=solvedCovariantCK p j (g q) (N q)
  let W:=actualChartVelocity p j.point (offsetDirection v)
  have Nrm : readPartial (readPartial X evolutionAxis) evolutionAxis q=solvedOrdinaryCK p j (g q) (N q):=P
  have TT := actual_native_history_second_form p evolutionAxis evolutionAxis H A
  rw [Nrm] at TT
  have P0 : secondForm G U C evolutionAxis evolutionAxis q=W :=
    TT.trans (solved_CK_coordinate_conversion p j (g q) (N q) A D)
  have T0 : targetVelocity G U C evolutionAxis q=actualChartVelocity p j.point j.sRate :=
    target_velocity_of_actual_history_pullback evolutionAxis H A
  have Ti (i : Fin 3) : targetVelocity G U C (d i) q=actualChartVelocity p j.point (j.spatialRate i) :=
    target_velocity_of_actual_history_pullback (d i) H A
  have Bij (i k : Fin 3) : secondForm G U C (d i) (d k) q=actualLowerSpatial p j i k :=
    actual_native_history_second_form p (d i) (d k) H A
  have Row : lowerGramLeft p j W=lowerGramRight p j (g q) := by
    have Q := solved_CK_rows_exact p j (g q) (N q) Ndet
    change analyticCKMatrix p j (N q) *ᵥ v=analyticCKRHS p j (g q) at Q
    rw [←actual_CK_matrix_represents_readout,LinearMap.toMatrix'_mulVec] at Q
    funext i
    have A := congrFun Q (Fin.castAdd 3 i)
    rw [actual_CK_map_entries,Fin.addCases_left,analyticCKRHS,Fin.addCases_left] at A
    exact A
  rw [←Row,P0]
  funext i
  induction i using Fin.addCases (m:=4) (n:=6) with
  | left l =>
    induction l using Fin.cases with
    | zero => simp only [accelerationGramRows,lowerGramLeft,Fin.addCases_left,Fin.cases_zero,T0]
    | succ l => simp only [accelerationGramRows,lowerGramLeft,Fin.addCases_left,Fin.cases_succ,Ti]
  | right l => simp only [accelerationGramRows,lowerGramLeft,Fin.addCases_right,Bij]

#print axioms actual_native_history_second_form
#print axioms actual_temporal_CK_transports_all_ten_gram_rows
end
end SAQG.Sections.Gravity.MaterialExterior
