import CK.FirstOrderBridge
import Gravity.MaterialCKSpatialFirstOrder
/-! Two early stages use their original smaller lower tensor tables.
No dormant transverse derivative is fitted, and no time-like
three-slot replacement is made for the z or x solve. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialCKFirstOrder SAQG.AnalyticCK Filter
open scoped Matrix Topology
noncomputable section
set_option maxHeartbeats 700000
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

theorem original_actual_Z_CK_unique
    (p : ChartParameters) (y : P) (r : TX P→LowerCKJet) (g : TX P→SpatialStageForcing)
    (N : TX P→Tangent) (c : TX P→Fin 8→ℝ)
    {X Y : TX P→MovingInput} {x : P} (U : AnalyticAt ℝ X (0,x)) (V : AnalyticAt ℝ Y (0,x))
    (F₀ : AnalyticAt ℝ (flatRhs (originalZStageFirstRhs p r g N c))
      (readArgs (fun _ : Unit=>y) (state (physExt (fun _ : Unit=>y) X) (0,x))))
    (E : ∀ᶠ q in 𝓝 ((0:ℝ),x),
      readPartial (readPartial X evolutionAxis) evolutionAxis q=
        originalZOrdinaryLowerOnly p (r q) (earlyZActualLower y X q) (g q) (N q) (c q) ∧
      readPartial (readPartial Y evolutionAxis) evolutionAxis q=
        originalZOrdinaryLowerOnly p (r q) (earlyZActualLower y Y q) (g q) (N q) (c q))
    (D : (fun j=>X (0,j)) =ᶠ[𝓝 x] (fun j=>Y (0,j)))
    (J : (fun j=>readPartial X evolutionAxis (0,j)) =ᶠ[𝓝 x] (fun j=>readPartial Y evolutionAxis (0,j))) :
    X=ᶠ[𝓝 ((0:ℝ),x)]Y :=
  original_second_order_CK_unique (fun _ : Unit=>y) (originalZStageFirstRhs p r g N c) U V F₀ E D J

theorem original_actual_X_CK_unique
    (p : ChartParameters) (z y : P) (r : TX P→LowerCKJet) (g : TX P→SpatialStageForcing)
    (N : TX P→Tangent) (c : TX P→Fin 5→ℝ)
    {X Y : TX P→MovingInput} {x : P} (U : AnalyticAt ℝ X (0,x)) (V : AnalyticAt ℝ Y (0,x))
    (F₀ : AnalyticAt ℝ (flatRhs (originalXStageFirstRhs p r g N c))
      (readArgs ![z,y] (state (physExt ![z,y] X) (0,x))))
    (E : ∀ᶠ q in 𝓝 ((0:ℝ),x),
      readPartial (readPartial X evolutionAxis) evolutionAxis q=
        originalXOrdinaryLowerOnly p (r q) (earlyXActualLower z y X q) (g q) (N q) (c q) ∧
      readPartial (readPartial Y evolutionAxis) evolutionAxis q=
        originalXOrdinaryLowerOnly p (r q) (earlyXActualLower z y Y q) (g q) (N q) (c q))
    (D : (fun j=>X (0,j)) =ᶠ[𝓝 x] (fun j=>Y (0,j)))
    (J : (fun j=>readPartial X evolutionAxis (0,j)) =ᶠ[𝓝 x] (fun j=>readPartial Y evolutionAxis (0,j))) :
    X=ᶠ[𝓝 ((0:ℝ),x)]Y :=
  original_second_order_CK_unique ![z,y] (originalXStageFirstRhs p r g N c) U V F₀ E D J
#print axioms original_actual_Z_CK_unique
#print axioms original_actual_X_CK_unique
end
end SAQG.Sections.Gravity.MaterialGramConnection
