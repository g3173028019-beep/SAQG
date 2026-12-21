import Gravity.MaterialCKMeasuredFreeDrive
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Asymptotics.Lemmas

/-! §9, 2728–2745. At a fixed physical lower jet, exactly the two
prescribed scalar acceleration forcings are changed. All ten Gram
rows and the lower mark remainder stay fixed. The Q change comes
from the actual y derivative of the P forcing. The solved acceleration
response is an identity, not a first-order modelling assumption. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open Filter Matrix Asymptotics
open scoped Matrix Matrix.Norms.Operator Topology
noncomputable section
set_option maxHeartbeats 1500000

def sourceTemporalHarmonicForcing (c : ChartParameters) (p : Reference)
    (n : ℕ) (ε ζ y : ℝ) (g : CKForcing) : CKForcing :=
  {g with
    registerP := g.registerP + sourceTemporalPIncrement n ε ζ 0 0 y
    registerPY := g.registerPY + deriv (sourceTemporalPIncrement n ε ζ 0 0) y
    completion := g.completion + actualSourceWIncrement c p n ε ζ y}

def solvedPhysicalTemporalAcceleration (c : ChartParameters) (j : LowerCKJet)
    (g : CKForcing) (W : Tangent) : Tangent :=
  offsetTangentLinear c j.point (solvedCovariantCK c j g W)

theorem original_actual_temporal_harmonic_full_row_variation
    (c : ChartParameters) (p : Reference) (j : LowerCKJet) (g : CKForcing)
    (n : ℕ) (ε ζ y : ℝ) (h : (analyticCKMatrix c j (quietPhysicalSeed p 2 y)).det ≠ 0) :
    analyticCKRHS c j (sourceTemporalHarmonicForcing c p n ε ζ y g) - analyticCKRHS c j g =
      actualCKMap c j (quietPhysicalSeed p 2 y) (actualHarmonicDriveOffsets c p j n ε ζ y) := by
  funext i
  induction i using Fin.addCases (m:=10) (n:=3) with
  | left i =>
    simp only [Pi.sub_apply, analyticCKRHS, Fin.addCases_left]
    have E : lowerGramRight c j (sourceTemporalHarmonicForcing c p n ε ζ y g) =
        lowerGramRight c j g := rfl
    rw [E, sub_self]
    unfold actualHarmonicDriveOffsets
    rw [map_smul, map_sub, map_smul, map_smul, 
      original_actual_chosen_quiet_seed_reads_exact_rows c p j 0 y h,
      original_actual_chosen_quiet_seed_reads_exact_rows c p j 1 y h]
    simp [quietSeedSelectedRhs]
  | right i =>
    have H := original_actual_temporal_drive_prescribes_true_P_Q_W c p j n ε ζ y h
    fin_cases i
    · change g.registerP + sourceTemporalPIncrement n ε ζ 0 0 y - g.registerP = _
      exact (add_sub_cancel_left ..).trans H.1.symm
    · change -(g.registerPY + deriv (sourceTemporalPIncrement n ε ζ 0 0) y) -
        localJetRemainder (movingActualMark c)
          (fun a : MovingInput × MovingInput=>decodedConnectionCorrection c a.1 a.2) j.angular -
        (-g.registerPY - localJetRemainder (movingActualMark c)
          (fun a : MovingInput × MovingInput=>decodedConnectionCorrection c a.1 a.2) j.angular) =
        actualCKMap c j (quietPhysicalSeed p 2 y) (actualHarmonicDriveOffsets c p j n ε ζ y) 11
      rw [H.2.1]
      ring
    · change g.completion + actualSourceWIncrement c p n ε ζ y - g.completion = _
      exact (add_sub_cancel_left ..).trans H.2.2.symm

/-- Full exact finite perturbation on the same true jet and completion.
No geometric mode, lower derivative, or frame is refitted. -/
theorem original_actual_temporal_harmonic_covariant_response
    (c : ChartParameters) (p : Reference) (j : LowerCKJet) (g : CKForcing)
    (n : ℕ) (ε ζ y : ℝ) (h : (analyticCKMatrix c j (quietPhysicalSeed p 2 y)).det ≠ 0) :
    solvedCovariantCK c j (sourceTemporalHarmonicForcing c p n ε ζ y g) (quietPhysicalSeed p 2 y) -
      solvedCovariantCK c j g (quietPhysicalSeed p 2 y) =
        actualHarmonicDriveOffsets c p j n ε ζ y := by
  let M := analyticCKMatrix c j (quietPhysicalSeed p 2 y)
  apply Matrix.mulVec_injective_iff_isUnit.mpr (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h))
  dsimp only [M]
  rw [←actual_CK_matrix_represents_readout, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,
    map_sub, solved_literal_CK_rows c j _ _ h, solved_literal_CK_rows c j g _ h]
  exact original_actual_temporal_harmonic_full_row_variation c p j g n ε ζ y h

/-- The same identity holds for the actual laboratory/body acceleration
decoded from the covariant solution, with the physical E₁,E₂ obtained
by the registered inverse. -/
theorem original_actual_temporal_harmonic_physical_response
    (c : ChartParameters) (p : Reference) (j : LowerCKJet) (g : CKForcing)
    (n : ℕ) (ε ζ y : ℝ) (h : (analyticCKMatrix c j (quietPhysicalSeed p 2 y)).det ≠ 0) :
    solvedPhysicalTemporalAcceleration c j (sourceTemporalHarmonicForcing c p n ε ζ y g) (quietPhysicalSeed p 2 y) -
      solvedPhysicalTemporalAcceleration c j g (quietPhysicalSeed p 2 y) =
        (2*ε*ζ) • (Real.sin (n*y) • actualChosenSeed c p j 0 y -
          ((n:ℝ)*Real.cos (n*y)) • actualChosenSeed c p j 1 y) := by
  unfold solvedPhysicalTemporalAcceleration
  rw [←map_sub, original_actual_temporal_harmonic_covariant_response c p j g n ε ζ y h]
  unfold actualHarmonicDriveOffsets
  simp only [map_smul,map_sub]
  rfl

theorem original_actual_temporal_harmonic_ordinary_response
    (c : ChartParameters) (p : Reference) (j : LowerCKJet) (g : CKForcing)
    (n : ℕ) (ε ζ y : ℝ) (h : (analyticCKMatrix c j (quietPhysicalSeed p 2 y)).det ≠ 0) :
    solvedOrdinaryCK c j (sourceTemporalHarmonicForcing c p n ε ζ y g) (quietPhysicalSeed p 2 y) -
      solvedOrdinaryCK c j g (quietPhysicalSeed p 2 y) =
        offsetDirection (actualHarmonicDriveOffsets c p j n ε ζ y) := by
  unfold solvedOrdinaryCK
  rw [sub_sub_sub_cancel_right]
  change offsetInclusion (solvedCovariantCK c j _ _) - offsetInclusion (solvedCovariantCK c j _ _) = _
  rw [←map_sub, original_actual_temporal_harmonic_covariant_response c p j g n ε ζ y h]
  rfl

/-- The genuine finite inverse's resolvent identity. Both inverse
factors are of the actual compared tables, with multiplication order
retained for the noncommuting rows. -/
theorem actual_native_resolvent_identity {i : Type*} [Fintype i] [DecidableEq i]
    (M L : Matrix i i ℝ) (hM : M.det ≠ 0) (hL : L.det ≠ 0) :
    M⁻¹ - L⁻¹ = M⁻¹ * (L - M) * L⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hL),
    Matrix.mul_one, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM), Matrix.one_mul]

#print axioms original_actual_temporal_harmonic_full_row_variation
#print axioms original_actual_temporal_harmonic_covariant_response
#print axioms original_actual_temporal_harmonic_physical_response
#print axioms original_actual_temporal_harmonic_ordinary_response
#print axioms actual_native_resolvent_identity
end
end SAQG.Sections.Gravity.MaterialGramConnection
