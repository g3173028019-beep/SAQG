import Gravity.MaterialCKRingSeedAnalytics
import Gravity.MaterialCKSpatialAnalytic
import Gravity.MaterialCKMeasuredMatrixDeck

/-! §9 two mark-normalized directions and the compensated third:
use exact literal measured rows with the physical quiet E3 completion,
whose prescribed scalar labels are true quiet pairings transported around
the ring. Near a nonsingular actual chart this selects the vector fields
analytically and preserves their native registered return. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
open Matrix
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialGramProjection
open SAQG.Sections.Gravity.MaterialExterior (originalRegisteredOffsetTwist)

def quietSeedCompletionReading (κ : ℝ) (p : Reference) (i : Fin 3) (y : ℝ) : ℝ :=
  targetPair κ (quietPhysicalSeed p i y) (quietPhysicalSeed p 2 y)

def quietSeedSelectedRhs (κ : ℝ) (p : Reference) (i : Fin 3) (y : ℝ) : Fin 13→ℝ :=
  Fin.addCases (m:=10) (n:=3) (fun _=>0)
    ![if i=0 then 1 else 0,if i=1 then 1 else 0,quietSeedCompletionReading κ p i y]

theorem original_quiet_seed_completion_reading_periodic (κ : ℝ) (p : Reference) (i : Fin 3) :
    Function.Periodic (quietSeedCompletionReading κ p i) (2*Real.pi) := by
  intro y
  unfold quietSeedCompletionReading
  rw [original_quiet_source_three_seeds_literal_deck p i,
    original_quiet_source_three_seeds_literal_deck p 2,original_material_deck_pair_invariant]

theorem original_quiet_seed_complete_rows_periodic (κ : ℝ) (p : Reference) (i : Fin 3) :
    Function.Periodic (quietSeedSelectedRhs κ p i) (2*Real.pi) := by
  intro y
  unfold quietSeedSelectedRhs
  rw [original_quiet_seed_completion_reading_periodic κ p i y]

theorem original_quiet_seed_completion_reading_analytic
    (κ : ℝ) (p : Reference) (hp : SourceRange p) (i : Fin 3) (y : ℝ) :
    AnalyticAt ℝ (quietSeedCompletionReading κ p i) y :=
  targetPair_analytic κ (original_all_quiet_physical_seeds_analytic p hp i y)
    (original_all_quiet_physical_seeds_analytic p hp 2 y)

def actualChosenSeedOffsets (c : ChartParameters) (p : Reference) (j : LowerCKJet)
    (i : Fin 3) (y : ℝ) : FieldOffsets :=
  (analyticCKMatrix c j (quietPhysicalSeed p 2 y))⁻¹ *ᵥ quietSeedSelectedRhs c.κ p i y

def actualChosenSeed (c : ChartParameters) (p : Reference) (j : LowerCKJet)
    (i : Fin 3) (y : ℝ) : Tangent :=
  actualChartVelocity c j.point (offsetDirection (actualChosenSeedOffsets c p j i y))

theorem original_actual_chosen_quiet_seed_reads_exact_rows
    (c : ChartParameters) (p : Reference) (j : LowerCKJet) (i : Fin 3) (y : ℝ)
    (h : (analyticCKMatrix c j (quietPhysicalSeed p 2 y)).det≠0) :
    actualCKMap c j (quietPhysicalSeed p 2 y) (actualChosenSeedOffsets c p j i y)=
      quietSeedSelectedRhs c.κ p i y := by
  rw [←LinearMap.toMatrix'_mulVec,actual_CK_matrix_represents_readout]
  unfold actualChosenSeedOffsets
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mulVec]

theorem original_actual_chosen_seed_is_reference_when_measured_same
    (c : ChartParameters) (p : Reference) (j : LowerCKJet) (i : Fin 3) (y : ℝ)
    (h : (analyticCKMatrix c j (quietPhysicalSeed p 2 y)).det≠0)
    (a : FieldOffsets)
    (hr : actualCKMap c j (quietPhysicalSeed p 2 y) a=quietSeedSelectedRhs c.κ p i y)
    (hv : actualChartVelocity c j.point (offsetDirection a)=quietPhysicalSeed p i y) :
    actualChosenSeed c p j i y=quietPhysicalSeed p i y := by
  have hA : actualChosenSeedOffsets c p j i y=a := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr
      ((analyticCKMatrix c j (quietPhysicalSeed p 2 y)).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h))
    rw [←actual_CK_matrix_represents_readout,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,
      original_actual_chosen_quiet_seed_reads_exact_rows c p j i y h,hr]
  unfold actualChosenSeed
  rw [hA,hv]

theorem original_actual_chosen_seed_jointly_analytic
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    (c : ChartParameters) (p : Reference) (hp : SourceRange p) {j : X→LowerCKJet} {y : X→ℝ}
    (hj : AnalyticCKJetAt j x) (hy : AnalyticAt ℝ y x)
    (hF : AnalyticFieldAt (movingLaboratory c) (movingU c) (movingInv c) (j x).point)
    (hM : AnalyticAt ℝ (movingActualMark c) ((j x).point,(j x).spatialRate 2))
    (h : (analyticCKMatrix c (j x) (quietPhysicalSeed p 2 (y x))).det≠0) (i : Fin 3) :
    AnalyticTangent (fun q=>actualChosenSeed c p (j q) i (y q)) x := by
  have hN₀ := original_all_quiet_physical_seeds_analytic p hp 2 (y x)
  have hN : AnalyticTangent (fun q=>quietPhysicalSeed p 2 (y q)) x :=
    ⟨fun k=>(hN₀.1 k).comp hy, hN₀.2.comp hy⟩
  have hRows := original_CK_actual_common_rows_joint_analytic c hj hN hF hM
  have hComp := (original_quiet_seed_completion_reading_analytic c.κ p hp i (y x)).comp hy
  have hR (a : Fin 13) : AnalyticAt ℝ (fun q=>quietSeedSelectedRhs c.κ p i (y q) a) x := by
    induction a using Fin.addCases (m:=10) (n:=3) with
    | left k => simpa only [quietSeedSelectedRhs,Fin.addCases_left] using
        (analyticAt_const : AnalyticAt ℝ (fun _ : X=>(0:ℝ)) x)
    | right k =>
      fin_cases k
      · exact analyticAt_const
      · exact analyticAt_const
      · exact hComp
  have hA : AnalyticAt ℝ (fun q=>actualChosenSeedOffsets c p (j q) i (y q)) x :=
    finite_analytic_mulvec_solve hRows h hR
  have hAz : AnalyticAt ℝ (fun q=>offsetDirection (actualChosenSeedOffsets c p (j q) i (y q))) x :=
    (analyticAt_const : AnalyticAt ℝ (fun _ : X=>(0:Spacetime)) x).prod hA
  exact targetVelocity_of_analytic_jet hF hj.point hAz

theorem original_actual_chosen_seed_literal_deck
    (c : ChartParameters) (p : Reference) (j : LowerCKJet) (i : Fin 3) (y : ℝ)
    (hC : DeckLowerAdmissibility c j)
    (h : (analyticCKMatrix c j (quietPhysicalSeed p 2 y)).det≠0)
    (h' : (analyticCKMatrix c (registeredCKLowerJet j) (physicalDeckTangent (quietPhysicalSeed p 2 y))).det≠0) :
    actualChosenSeed c p (registeredCKLowerJet j) i (y+2*Real.pi)=
      physicalDeckTangent (actualChosenSeed c p j i y) := by
  let N := quietPhysicalSeed p 2 y
  let M := analyticCKMatrix c (registeredCKLowerJet j) (physicalDeckTangent N)
  let a := actualChosenSeedOffsets c p j i y
  let b := actualChosenSeedOffsets c p (registeredCKLowerJet j) i (y+2*Real.pi)
  have hN : quietPhysicalSeed p 2 (y+2*Real.pi)=physicalDeckTangent N :=
    original_quiet_source_three_seeds_literal_deck p 2 y
  have hb : M *ᵥ b=quietSeedSelectedRhs c.κ p i y := by
    have hb' : (analyticCKMatrix c (registeredCKLowerJet j) (quietPhysicalSeed p 2 (y+2*Real.pi))).det≠0 := by
      rw [hN]
      exact h'
    have HH := original_actual_chosen_quiet_seed_reads_exact_rows c p (registeredCKLowerJet j) i (y+2*Real.pi) hb'
    rw [hN,original_quiet_seed_complete_rows_periodic c.κ p i y] at HH
    unfold M b
    rw [←actual_CK_matrix_represents_readout,LinearMap.toMatrix'_mulVec]
    exact HH
  have ha : actualCKMap c j N a=quietSeedSelectedRhs c.κ p i y :=
    original_actual_chosen_quiet_seed_reads_exact_rows c p j i y h
  have hx : b=originalRegisteredOffsetTwist a := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h'))
    rw [hb]
    have H := original_actual_CK_measured_matrix_deck c j N a hC
    rw [ha] at H
    unfold M
    rw [←actual_CK_matrix_represents_readout,LinearMap.toMatrix'_mulVec]
    exact H.symm
  change actualChartVelocity c (registeredDeck j.point) (offsetDirection b)=
    physicalDeckTangent (actualChartVelocity c j.point (offsetDirection a))
  rw [hx]
  change targetVelocity (movingLaboratory c) (movingU c) (movingInv c) (registeredDeckRate (offsetDirection a))
      (registeredDeck j.point)=physicalDeckTangent
    (targetVelocity (movingLaboratory c) (movingU c) (movingInv c) (offsetDirection a) j.point)
  exact original_material_chart_velocity_deck c j.point (offsetDirection a) hC.fields hC.fieldsDeck

#print axioms original_quiet_seed_completion_reading_periodic
#print axioms original_quiet_seed_complete_rows_periodic
#print axioms original_quiet_seed_completion_reading_analytic
#print axioms original_actual_chosen_quiet_seed_reads_exact_rows
#print axioms original_actual_chosen_seed_is_reference_when_measured_same
#print axioms original_actual_chosen_seed_jointly_analytic
#print axioms original_actual_chosen_seed_literal_deck
end SAQG.Sections.Gravity.MaterialGramConnection
