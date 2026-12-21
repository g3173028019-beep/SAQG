import CK.FirstOrderBridge
import Gravity.MaterialCKActualFirstOrder
import Gravity.MaterialCKAnalyticSolve
/-! Instantiate uniqueness on the original temporal solve with its measured
matrix, forcing, connection and literal enlarged argument. -/
namespace SAQG.Sections.Gravity.MaterialCKActualFirstOrder
open SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramProjection
open SAQG.AnalyticCK Filter Matrix
open scoped Topology Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1500000
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
abbrev TemporalArgs (P : Type*) := CKArguments P MovingInput (Fin 3)
def temporalArgsLower (a : TemporalArgs P) : LowerCKJet :=
  ⟨a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2⟩

theorem original_actual_temporal_rhs_analytic (p : ChartParameters)
    (g : TX P→CKForcing) (N : TX P→Tangent) (b : TemporalArgs P)
    (hrows : AnalyticRows (fun q : TemporalArgs P=>analyticCKMatrix p (temporalArgsLower q) (N q.1)) b)
    (hR : ∀ i,AnalyticAt ℝ (fun q : TemporalArgs P=>analyticCKRHS p (temporalArgsLower q) (g q.1) i) b)
    (hm : (analyticCKMatrix p (temporalArgsLower b) (N b.1)).det≠0)
    (hF : AnalyticFieldAt (movingLaboratory p) (MaterialMarkRemainder.movingU p)
      (MaterialMarkRemainder.movingInv p) (temporalArgsLower b).point)
    (hD : (offsetDecodedMatrix p (temporalArgsLower b).point).det≠0) :
    AnalyticAt ℝ (flatRhs (actualTemporalCkRhs p g N)) b := by
  change AnalyticAt ℝ (fun q : TemporalArgs P=>solvedOrdinaryCK p (temporalArgsLower q) (g q.1) (N q.1)) b
  let T := (Fin 3→MovingInput) × (Fin 3→Fin 3→MovingInput) × (Fin 3→MovingInput)
  let R := MovingInput × MovingInput × T
  let c : TemporalArgs P→L[ℝ]R := ContinuousLinearMap.snd ℝ (TX P) R
  let d : R→L[ℝ]MovingInput := ContinuousLinearMap.fst ℝ MovingInput (MovingInput×T)
  let e : R→L[ℝ](MovingInput×T) := ContinuousLinearMap.snd ℝ MovingInput (MovingInput×T)
  let f : (MovingInput×T)→L[ℝ]MovingInput := ContinuousLinearMap.fst ℝ MovingInput T
  have A : AnalyticAt ℝ (fun q : TemporalArgs P=>(temporalArgsLower q).point) b := (d.comp c).analyticAt b
  have B : AnalyticAt ℝ (fun q : TemporalArgs P=>(temporalArgsLower q).sRate) b := (f.comp (e.comp c)).analyticAt b
  exact analytic_ordinary_CK_near_nonsingular p _ _ _ hrows hR hm hF hD A B

/-- The original second-order ordinary-coordinate temporal solution is
unique as an analytic germ, when the actual input histories share
the prescribed position and velocity profiles. -/
theorem original_actual_temporal_CK_unique (p : ChartParameters)
    (u : Fin 3→P) (g : TX P→CKForcing) (N : TX P→Tangent)
    {X Y : TX P→MovingInput} {x : P} (U : AnalyticAt ℝ X (0,x)) (V : AnalyticAt ℝ Y (0,x))
    (F₀ : AnalyticAt ℝ (flatRhs (actualTemporalCkRhs p g N)) (readArgs u (state (physExt u X) (0,x))))
    (E : ∀ᶠ q in 𝓝 ((0:ℝ),x),
      readPartial (readPartial X evolutionAxis) evolutionAxis q =
        solvedOrdinaryCK p (actualTemporalLowerJet u X q) (g q) (N q) ∧
      readPartial (readPartial Y evolutionAxis) evolutionAxis q =
        solvedOrdinaryCK p (actualTemporalLowerJet u Y q) (g q) (N q))
    (D : (fun y=>X (0,y)) =ᶠ[𝓝 x] (fun y=>Y (0,y)))
    (J : (fun y=>readPartial X evolutionAxis (0,y)) =ᶠ[𝓝 x] (fun y=>readPartial Y evolutionAxis (0,y))) :
    X=ᶠ[𝓝 ((0:ℝ),x)]Y :=
  original_second_order_CK_unique u (actualTemporalCkRhs p g N) U V F₀ E D J
#print axioms original_actual_temporal_rhs_analytic
#print axioms original_actual_temporal_CK_unique
end
end SAQG.Sections.Gravity.MaterialCKActualFirstOrder
