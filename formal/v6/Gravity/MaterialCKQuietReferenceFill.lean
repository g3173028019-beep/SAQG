import Gravity.MaterialCKSpatialAnalytic
import Gravity.MaterialCKMeasuredMatrixDeck
import Gravity.MaterialNativeLabTangents

/-! Fixed unused reference jets for earlier z/x completions: the
literal quiet ring, ordinary native spacetime axes, no dynamical
second-s derivative. Their analytic dependence and registration
are derived, not postulated for some arbitrary filling. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 960000
open Matrix
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference

def chosenQuietCompletionJet (y : ℝ) : LowerCKJet :=
  ⟨(materialRingPoint y,0),nativeQuietDirection 1 0 0 0,
    ![nativeQuietDirection 0 1 0 0,nativeQuietDirection 0 0 1 0,nativeQuietDirection 0 0 0 1],
    fun _ _=>0,fun _=>0⟩

private theorem zero_deck_offsets : registeredDeckOffsets (0:FieldOffsets)=0 := by
  funext i
  fin_cases i <;> simp [registeredDeckOffsets]

private theorem quiet_axis_deck (t z x y : ℝ) :
    registeredDeckRate (nativeQuietDirection t z x y)=nativeQuietDirection t z x y := by
  change (((t,x,z,y),registeredDeckOffsets (0:FieldOffsets)) : MovingInput)=((t,x,z,y),0)
  rw [zero_deck_offsets]

private theorem zero_deck_rate : registeredDeckRate (0:MovingInput)=0 := by
  change (((0:Spacetime),registeredDeckOffsets (0:FieldOffsets)) : MovingInput)=0
  rw [zero_deck_offsets]
  rfl

theorem original_quiet_completion_fill_deck (y : ℝ) :
    chosenQuietCompletionJet (y+2*Real.pi)=registeredCKLowerJet (chosenQuietCompletionJet y) := by
  have hq : registeredDeck ((materialRingPoint y,0):MovingInput)=
      (materialRingPoint (y+2*Real.pi),0) := by
    change ((0,0,0,y+2*Real.pi),registeredDeckOffsets (0:FieldOffsets))=((0,0,0,y+2*Real.pi),0)
    rw [zero_deck_offsets]
  have hsp (i : Fin 3) :
      registeredDeckRate ((chosenQuietCompletionJet y).spatialRate i)=
        (chosenQuietCompletionJet (y+2*Real.pi)).spatialRate i := by
    fin_cases i <;> apply quiet_axis_deck
  have hsp' : (fun i=>registeredDeckRate ((chosenQuietCompletionJet y).spatialRate i))=
      (chosenQuietCompletionJet (y+2*Real.pi)).spatialRate := funext hsp
  unfold registeredCKLowerJet
  rw [hsp']
  unfold chosenQuietCompletionJet
  rw [hq,quiet_axis_deck]
  simp only [zero_deck_rate]

theorem original_quiet_completion_jet_analytic (y : ℝ) :
    AnalyticCKJetAt chosenQuietCompletionJet y := by
  refine ⟨?_,analyticAt_const,fun _=>analyticAt_const,fun _ _=>analyticAt_const,fun _=>analyticAt_const⟩
  have hz : AnalyticAt ℝ (fun _ : ℝ=>(0:ℝ)) y := analyticAt_const
  have harr : AnalyticAt ℝ (fun x : ℝ=>((0,0,0,x) : Spacetime)) y :=
    hz.prod (hz.prod (hz.prod analyticAt_id))
  exact harr.prod analyticAt_const

#print axioms original_quiet_completion_fill_deck
#print axioms original_quiet_completion_jet_analytic
end SAQG.Sections.Gravity.MaterialGramConnection
