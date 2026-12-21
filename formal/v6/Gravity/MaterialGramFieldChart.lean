import Gravity.MaterialGramAcceleration

/-! The exact finite rows of §9 in the ordinary moving parameter chart.
This records the typed remaining bridge between a chosen target frame
and the thirteen offset columns, rather than using the frozen inverse
for unrelated moving data. -/

open Matrix Set Filter
open scoped Topology Matrix Matrix.Norms.Operator ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1100000
set_option linter.constructorNameAsVariable false

theorem movingLab_analytic (p : ChartParameters) {q : MovingInput}
    (h : AnalyticAt ℝ (movingActualField p) q) (i : Fin 5) :
    AnalyticAt ℝ (fun u => movingLaboratory p u i) q := by
  fin_cases i
  · exact analyticAt_fst.comp h
  · exact (analyticAt_fst.comp analyticAt_snd).comp h
  · exact (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).comp h
  · exact (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).comp h
  · exact (analyticAt_fst.comp (analyticAt_snd.comp
      (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)))).comp h

theorem movingMatrix_analytic (p : ChartParameters) {q : MovingInput}
    (h : AnalyticAt ℝ (movingActualField p) q) :
    AnalyticAt ℝ (movingU p) q := by
  have H : AnalyticAt ℝ (fun v : LaboratoryCompact => v.2.2.2.2.2) (movingActualField p q) :=
    analyticAt_snd.comp
      (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)))
  exact H.comp h

private def actualCompactUnit (p : ChartParameters) (q : MovingInput) : M3ˣ :=
  ⟨movingU p q,movingInv p q,mul_eq_one_comm.mp (moving_actual_inverse p q),
    moving_actual_inverse p q⟩

theorem actual_moving_full_target_analytic (p : ChartParameters) {q : MovingInput}
    (h : AnalyticAt ℝ (movingActualField p) q) :
    AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q := by
  have hu := movingMatrix_analytic p h
  have he : (fun u => Ring.inverse (movingU p u))=movingInv p := by
    funext u
    exact Ring.inverse_unit (actualCompactUnit p u)
  have hr : AnalyticAt ℝ (Ring.inverse : M3→M3) (movingU p q) :=
    analyticAt_inverse (𝕜:=ℝ) (actualCompactUnit p q)
  have hi : AnalyticAt ℝ (fun u => Ring.inverse (movingU p u)) q :=
    AnalyticAt.comp (f:=movingU p) hr hu
  rw [he] at hi
  exact ⟨movingLab_analytic p h,hu,hi,Filter.Eventually.of_forall (moving_actual_inverse p)⟩


#print axioms actual_moving_full_target_analytic

end
end SAQG.Sections.Gravity.MaterialGramConnection

