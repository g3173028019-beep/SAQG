import Gravity.MaterialCKSeedCompletion
import Gravity.MaterialCKFreeData
import Gravity.MaterialCKQuietReferenceFill
import Gravity.MaterialCKRemainderDeck

/-! Exact native prescribed source data over the registered circle.
Early free completion scalars are readings on the actual quiet
covariant acceleration. Temporal increments reproduce the two actual
projections of the manuscript's A_d, not two unrelated fits. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
open Matrix Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialExterior (originalRegisteredOffsetTwist)

def quietReferenceCovariantOffsets (c : ChartParameters) (y : ℝ) (s : Fin 3) : FieldOffsets :=
  (decodedConnectionCorrection c (chosenQuietCompletionJet y).point
    ((chosenQuietCompletionJet y).spatialRate s)).2

/-- Completion values come from the reference projection on the actual
quiet lift, not from supplying a presumed unknown acceleration. -/
def quietZFreeReadings (c : ChartParameters) (p : Reference) (y : ℝ) : Fin 8→ℝ :=
  fun i=>(originalZCompleted c (chosenQuietCompletionJet y) (quietPhysicalSeed p 2 y) *ᵥ
    quietReferenceCovariantOffsets c y 0) (Fin.natAdd 5 i)

def quietXFreeReadings (c : ChartParameters) (p : Reference) (y : ℝ) : Fin 5→ℝ :=
  fun i=>(originalXCompleted c (chosenQuietCompletionJet y) (quietPhysicalSeed p 2 y) *ᵥ
    quietReferenceCovariantOffsets c y 1) (Fin.natAdd 8 i)

theorem original_actual_quiet_reference_acceleration_deck (c : ChartParameters) (y : ℝ) (s : Fin 3)
    (h : ActualConnectionDeckNeighborhood c ((chosenQuietCompletionJet y).point,(chosenQuietCompletionJet y).spatialRate s)) :
    quietReferenceCovariantOffsets c (y+2*Real.pi) s=
      originalRegisteredOffsetTwist (quietReferenceCovariantOffsets c y s) := by
  have he := (original_actual_CK_connection_and_derivative_deck c
    ((chosenQuietCompletionJet y).point,(chosenQuietCompletionJet y).spatialRate s) 0 h).1
  unfold quietReferenceCovariantOffsets
  rw [original_quiet_completion_fill_deck]
  exact congrArg Prod.snd he

theorem original_actual_early_reference_free_data_deck (c : ChartParameters) (p : Reference) (y : ℝ)
    (h : DeckLowerAdmissibility c (chosenQuietCompletionJet y))
    (hz : ActualConnectionDeckNeighborhood c ((chosenQuietCompletionJet y).point,(chosenQuietCompletionJet y).spatialRate 0))
    (hx : ActualConnectionDeckNeighborhood c ((chosenQuietCompletionJet y).point,(chosenQuietCompletionJet y).spatialRate 1)) :
    quietZFreeReadings c p (y+2*Real.pi)=quietZFreeReadings c p y ∧
    quietXFreeReadings c p (y+2*Real.pi)=quietXFreeReadings c p y := by
  constructor
  · unfold quietZFreeReadings
    rw [original_actual_quiet_reference_acceleration_deck c y 0 hz,original_quiet_completion_fill_deck,
      original_quiet_source_three_seeds_literal_deck]
    rw [(original_actual_early_completed_z_x_deck c (chosenQuietCompletionJet y) (quietPhysicalSeed p 2 y)
      (quietReferenceCovariantOffsets c y 0) h).1]
  · unfold quietXFreeReadings
    rw [original_actual_quiet_reference_acceleration_deck c y 1 hx,original_quiet_completion_fill_deck,
      original_quiet_source_three_seeds_literal_deck]
    rw [(original_actual_early_completed_z_x_deck c (chosenQuietCompletionJet y) (quietPhysicalSeed p 2 y)
      (quietReferenceCovariantOffsets c y 1) h).2]

def actualHarmonicDriveOffsets (c : ChartParameters) (p : Reference) (j : LowerCKJet)
    (n : ℕ) (ε ζ y : ℝ) : FieldOffsets :=
  (2*ε*ζ) • (Real.sin (n*y) • actualChosenSeedOffsets c p j 0 y-
    ((n:ℝ)*Real.cos (n*y)) • actualChosenSeedOffsets c p j 1 y)

def actualSourceWIncrement (c : ChartParameters) (p : Reference) (n : ℕ) (ε ζ y : ℝ) : ℝ :=
  2*ε*ζ*(Real.sin (n*y)*quietSeedCompletionReading c.κ p 0 y-
    ((n:ℝ)*Real.cos (n*y))*quietSeedCompletionReading c.κ p 1 y)

theorem original_actual_temporal_W_increment_periodic
    (c : ChartParameters) (p : Reference) (n : ℕ) (ε ζ τ₂ t : ℝ) :
    Function.Periodic (fun y=>sourceTemporalCompletionIncrement (actualSourceWIncrement c p n ε ζ y) τ₂ t)
      (2*Real.pi) := by
  intro y
  unfold actualSourceWIncrement sourceTemporalCompletionIncrement
  dsimp only
  rw [mul_add (n:ℝ) y,Real.sin_add_nat_mul_two_pi,Real.cos_add_nat_mul_two_pi,
    original_quiet_seed_completion_reading_periodic c.κ p 0 y,
    original_quiet_seed_completion_reading_periodic c.κ p 1 y]

theorem original_actual_temporal_W_increment_analytic
    (c : ChartParameters) (p : Reference) (hp : SourceRange p) (n : ℕ) (ε ζ τ₂ t y : ℝ) :
    AnalyticAt ℝ (fun r=>sourceTemporalCompletionIncrement (actualSourceWIncrement c p n ε ζ r) τ₂ t) y := by
  have hn : AnalyticAt ℝ (fun _ : ℝ=>(n:ℝ)) y := analyticAt_const
  have hy : AnalyticAt ℝ (fun r : ℝ=>(n:ℝ)*r) y := hn.mul analyticAt_id
  have hsin := Real.analyticAt_sin.comp hy
  have hcos := Real.analyticAt_cos.comp hy
  have h0 := original_quiet_seed_completion_reading_analytic c.κ p hp 0 y
  have h1 := original_quiet_seed_completion_reading_analytic c.κ p hp 1 y
  have hscale : AnalyticAt ℝ (fun _ : ℝ=>(2*ε*ζ:ℝ)) y := analyticAt_const
  have ht : AnalyticAt ℝ (fun _ : ℝ=>(τ₂*t^2/2:ℝ)) y := analyticAt_const
  exact (hscale.mul ((hsin.mul h0).sub ((hn.mul hcos).mul h1))).add ht

theorem original_actual_temporal_drive_prescribes_true_P_Q_W
    (c : ChartParameters) (p : Reference) (j : LowerCKJet) (n : ℕ) (ε ζ y : ℝ)
    (h : (analyticCKMatrix c j (quietPhysicalSeed p 2 y)).det≠0) :
    let A := actualCKMap c j (quietPhysicalSeed p 2 y) (actualHarmonicDriveOffsets c p j n ε ζ y)
    A 10=sourceTemporalPIncrement n ε ζ 0 0 y ∧
    A 11= -deriv (sourceTemporalPIncrement n ε ζ 0 0) y ∧
    A 12=actualSourceWIncrement c p n ε ζ y := by
  unfold actualHarmonicDriveOffsets
  rw [map_smul,map_sub,map_smul,map_smul,
    original_actual_chosen_quiet_seed_reads_exact_rows c p j 0 y h,
    original_actual_chosen_quiet_seed_reads_exact_rows c p j 1 y h]
  have hder := (original_actual_source_P_drive_y_derivative n ε ζ 0 0 y).deriv
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,quietSeedSelectedRhs,sourceTemporalPIncrement,
    actualSourceWIncrement] at *
  refine ⟨?_,?_,?_⟩
  · change 2*ε*ζ*(Real.sin (n*y)*1-((n:ℝ)*Real.cos (n*y))*0)=_
    ring
  · change 2*ε*ζ*(Real.sin (n*y)*0-((n:ℝ)*Real.cos (n*y))*1)=_
    rw [hder]
    ring
  · rfl

#print axioms original_actual_quiet_reference_acceleration_deck
#print axioms original_actual_early_reference_free_data_deck
#print axioms original_actual_temporal_W_increment_periodic
#print axioms original_actual_temporal_W_increment_analytic
#print axioms original_actual_temporal_drive_prescribes_true_P_Q_W
end SAQG.Sections.Gravity.MaterialGramConnection
