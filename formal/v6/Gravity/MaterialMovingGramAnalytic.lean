import Gravity.MaterialMovingGram
import Gravity.MaterialGramProjectionAnalytic

/-! The actually projected moving registration directions are analytic
along the literal admissible angular field, at the precise finite minors. -/

open Matrix
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramProjection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 730000
set_option linter.constructorNameAsVariable false

theorem literal_corrected_registration_analytic_along (p : ChartParameters)
    (z : ℝ→MovingInput × MovingInput) (y : ℝ) (s : MovingInput) (dirs : Fin 3→MovingInput)
    (K : ℝ→GramControls) (S : ℝ→SeedColumns)
    (hz : AnalyticAt ℝ z y) (hF : AnalyticAt ℝ (movingActualField p) (z y).1)
    (hM : AnalyticAt ℝ (movingActualMark p) (z y))
    (hk : AnalyticRows K y) (hs : AnalyticRows S y)
    (hg0 : (movingGramBlock p (z y).1 s dirs*K y).det≠0)
    (hr0 : (seedReadings (movingGramBlock p (z y).1 s dirs) (K y)
      (movingRegistrationBlock p z y) (S y)).det≠0) :
    AnalyticRows (fun a => correctedKernelPair
      (movingGramBlock p (z a).1 s dirs) (K a) (movingRegistrationBlock p z a) (S a)) y := by
  let g := fun a => movingGramBlock p (z a).1 s dirs
  let r := movingRegistrationBlock p z
  have hq : AnalyticAt ℝ (fun a : ℝ => (z a).1) y := analyticAt_fst.comp hz
  have hg : AnalyticRows g y := by
    intro i j
    have hj := movingGramBlock_entry_analytic p (actual_moving_full_target_analytic p hF) s dirs i j
    exact AnalyticAt.comp (f:=fun a : ℝ => (z a).1) hj hq
  have hr : AnalyticRows r y := fun i j => movingRegistrationBlock_entry_analytic p z y hz hM i j
  exact analytic_correctedKernelPair hg hk hr hs hg0 hr0

#print axioms literal_corrected_registration_analytic_along

end
end SAQG.Sections.Gravity.MaterialGramConnection

