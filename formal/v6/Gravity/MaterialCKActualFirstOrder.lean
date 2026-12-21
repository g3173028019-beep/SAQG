import Gravity.MaterialCKFirstOrder
import Gravity.MaterialCKPrincipalLinear

/-! The prior first-order reduction applied to the literal source
temporal extension. This is the geometric three-transverse-axis solve,
incl. the actual moving mark, curvature and connection; no equality
to a fitted RHS and no analytic solution is assumed to exist. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
open Set
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialCKActualFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKFirstOrder

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def actualTemporalCkRhs (p : ChartParameters)
    (g : (ℝ×P)→CKForcing) (N : (ℝ×P)→Tangent) : CKLowerRhs P MovingInput (Fin 3) :=
  fun q X V D K L=>solvedOrdinaryCK p ⟨X,V,D,K,L⟩ (g q) (N q)

def actualTemporalLowerJet (u : Fin 3→P) (X : (ℝ×P)→MovingInput) (q : ℝ×P) : LowerCKJet :=
  ⟨X q, readPartial X evolutionAxis q,
    fun i=>readPartial X (transverseAxis (u i)) q,
    fun i j=>readPartial (readPartial X (transverseAxis (u j))) (transverseAxis (u i)) q,
    fun i=>readPartial (readPartial X evolutionAxis) (transverseAxis (u i)) q⟩

/-- The exact first-order extended system gives the actual coordinate
acceleration, with only the paper's previously defined lower-tensor read,
and with no independent values remaining in the spatial jet variables. -/
theorem original_actual_temporal_first_order_coordinate_recovery (p : ChartParameters)
    (u : Fin 3→P) (g : (ℝ×P)→CKForcing) (N : (ℝ×P)→Tangent)
    {X V : (ℝ×P)→MovingInput} {W : Fin 3→(ℝ×P)→MovingInput}
    {a b t₀ : ℝ} {O : Set P} (hO : IsOpen O) (h₀ : t₀∈Ioo a b)
    (hX : ∀ t∈Ioo a b, ∀ z∈O, AnalyticAt ℝ X (t,z))
    (hW : ∀ t∈Ioo a b, ∀ z∈O, ∀ i, DifferentiableAt ℝ (W i) (t,z))
    (hFirst : ∀ t∈Ioo a b, ∀ z∈O, CKFirstOrderAt u (actualTemporalCkRhs p g N) X V W (t,z))
    (hW₀ : ∀ z∈O, ∀ i, W i (t₀,z)=readPartial X (transverseAxis (u i)) (t₀,z)) :
    ∀ t∈Ioo a b, ∀ z∈O,
      (∀ i, W i (t,z)=readPartial X (transverseAxis (u i)) (t,z)) ∧
      readPartial (readPartial X evolutionAxis) evolutionAxis (t,z)=
        solvedOrdinaryCK p (actualTemporalLowerJet u X (t,z)) (g (t,z)) (N (t,z)) :=
  original_ck_first_to_second u (actualTemporalCkRhs p g N) hO h₀ hX hW hFirst hW₀

/-- Conversely the actual coordinate evolution takes exactly the genuine
coupled first-order form with the actual time derivative and lower jets. -/
theorem original_actual_temporal_coordinate_first_order (p : ChartParameters)
    (u : Fin 3→P) (g : (ℝ×P)→CKForcing) (N : (ℝ×P)→Tangent)
    {X : (ℝ×P)→MovingInput} {q : ℝ×P} (hX : AnalyticAt ℝ X q)
    (h : readPartial (readPartial X evolutionAxis) evolutionAxis q =
      solvedOrdinaryCK p (actualTemporalLowerJet u X q) (g q) (N q)) :
    CKFirstOrderAt u (actualTemporalCkRhs p g N) X (readPartial X evolutionAxis)
      (fun i=>readPartial X (transverseAxis (u i))) q :=
  original_ck_second_to_first u (actualTemporalCkRhs p g N) hX h

#print axioms original_actual_temporal_first_order_coordinate_recovery
#print axioms original_actual_temporal_coordinate_first_order
end SAQG.Sections.Gravity.MaterialCKActualFirstOrder
