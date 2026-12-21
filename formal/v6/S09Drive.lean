import S09Solve
import Gravity.MaterialCKActualComputedAmplitudeLimit

/-! Read the full driven acceleration against a moving normal.
Only the width-orthogonal cut is used. In particular, the initial
normal and its derivative need not be equal. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.S09
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

open SAQG.Sections.Gravity.MaterialGramProjection
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialCauchyControl
open SAQG.Quantum.MaterialTwelveRows (phaseVector meridianVector)

theorem pair_sub (κ : ℝ) (v x y : Tangent) :
    targetPair κ v (x-y) = targetPair κ v x - targetPair κ v y := by
  rw [targetPair_symm κ v,targetPair_symm κ v x,targetPair_symm κ v y]
  exact (targetLowering κ v).map_sub x y

theorem quiet_completion (p : ChartParameters) (r : Reference) (y : ℝ) :
    targetPair p.κ (N p (temporalQuietRing 0 y)) (quietPhysicalSeed r 2 y) = 0 := by
  have H : N p (temporalQuietRing 0 y) = temporalQuietWidth := by
    unfold N actualCircularWidthNormal actualCircularArcPhase
    rw [actual_quiet_arc_phase_on_time_line]
    simp [temporalQuietWidth,temporalQuietRing]
  rw [H,targetPair_symm,actual_quiet_arc_transport_pair_width]
  simp [quietPhysicalSeed,quietNativeToActual,E3,H0,addV,smulV,meridianVector,phaseVector]

theorem corrected_deriv (κ : ℝ) (X Y E : Tangent) :
    HasDerivAt (fun e => actualCorrectedMovingNormal κ e X Y E)
      (targetPair κ E Y • X) 0 := by
  have h : HasDerivAt (fun e : ℝ => 1+e^2*targetPair κ Y Y) 0 0 := by
    simpa [id_eq] using
      ((((hasDerivAt_id (0:ℝ)).fun_pow 2).mul_const (targetPair κ Y Y)).const_add 1)
  have hL : HasDerivAt (fun e => actualMaterialLaunchLapse κ e Y) 0 0 := by
    have S := h.sqrt (by norm_num)
    simp only [zero_div] at S
    exact S
  have z : actualMaterialLaunchLapse κ 0 Y = 1 := by simp [actualMaterialLaunchLapse]
  have D := ((hasDerivAt_id (0:ℝ)).mul_const (targetPair κ E Y)).fun_div hL (by rw [z]; norm_num)
  simp only [z,id_eq,one_mul,mul_one,zero_mul,mul_zero,sub_zero,one_pow,div_one] at D
  exact (D.smul_const X).const_add E

namespace Launch
variable {p : ChartParameters} (b : Launch p)

def drive (r : Reference) (n : ℕ) (ζ y e : ℝ) := solvedPhysicalTemporalAcceleration p
  (b.jet e) (sourceTemporalHarmonicForcing p r n e ζ y quiet) (quietPhysicalSeed r 2 y)

def seed (r : Reference) (y : ℝ) (i : Fin 3) := actualChosenSeed p r (b.jet 0) i y

def kick (r : Reference) (n : ℕ) (ζ y : ℝ) : Tangent :=
  (2*ζ) • (Real.sin (n*y) • b.seed r y 0 -
          ((n:ℝ)*Real.cos (n*y)) • b.seed r y 1)

theorem kick_eq (r : Reference) (n : ℕ) (ζ y : ℝ) :
    offsetTangentLinear p b.q ((analyticCKMatrix p (b.jet 0) (quietPhysicalSeed r 2 y))⁻¹ *ᵥ
      actualUnitDriveReadout p r n ζ y) = b.kick r n ζ y := by
  unfold actualUnitDriveReadout
  rw [Matrix.mulVec_smul,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,
    map_smul,map_sub,map_smul,map_smul]
  rfl

theorem driven (r : Reference) (n : ℕ) (ζ y : ℝ)
    (hr : b.q = temporalQuietRing 0 y)
    (hD : (offsetDecodedMatrix p b.q).det ≠ 0) (hj : AnalyticCKJetAt b.jet 0)
    (hM : AnalyticAt ℝ (movingActualMark p) (b.q,b.s 2))
    (hd : (analyticCKMatrix p (b.jet 0) (quietPhysicalSeed r 2 y)).det ≠ 0) :
    b.drive r n ζ y 0 = (-(Real.sinh p.η)^2) • N p b.q ∧
    HasDerivAt (b.drive r n ζ y) (b.kick r n ζ y + (-(2 * Real.sinh p.η * b.a)) • N p b.q) 0 := by
  let W := quietPhysicalSeed r 2 y
  let A := fun e => solvedPhysicalTemporalAcceleration p (b.jet e) quiet W
  have U := b.undriven W (by rw [hr]; exact quiet_completion p r y) hD hj hM hd
  have D := (original_actual_physical_drive_derivative_at_fixed_initial_point p r
    (fun _ => quiet) n ζ y hj b.hF hM hd (Eventually.of_forall fun _ => rfl)).1
  have d : HasDerivAt (fun e => b.drive r n ζ y e - A e) (b.kick r n ζ y) 0 := by
    rw [← b.kick_eq]
    exact D
  constructor
  · have E := original_actual_temporal_harmonic_physical_response p r (b.jet 0) quiet n 0 ζ y hd
    rw [mul_zero,zero_mul,zero_smul] at E
    exact (sub_eq_zero.mp E).trans U.1
  · have u : HasDerivAt A ((-(2 * Real.sinh p.η * b.a)) • N p b.q) 0 := U.2
    have G := d.fun_add u
    simp only [sub_add_cancel] at G
    exact G

def corrected (E : Tangent) (e : ℝ) :=
  actualCorrectedMovingNormal p.κ e (b.V 0) (vel p b.q b.d) E

theorem projected (r : Reference) (n : ℕ) (ζ y : ℝ)
    (hr : b.q = temporalQuietRing 0 y)
    (hD : (offsetDecodedMatrix p b.q).det ≠ 0) (hj : AnalyticCKJetAt b.jet 0)
    (hM : AnalyticAt ℝ (movingActualMark p) (b.q,b.s 2))
    (hd : (analyticCKMatrix p (b.jet 0) (quietPhysicalSeed r 2 y)).det ≠ 0)
    (E : Tangent) (hE : targetPair p.κ E (N p b.q)=0) :
    let f := fun e => -(targetPair p.κ (b.corrected E e) (b.drive r n ζ y e))/2
    f 0 = 0 ∧ HasDerivAt f (-ζ * Real.sin (n*y) * targetPair p.κ E (b.seed r y 0)
      + ζ*n * Real.cos (n*y) * targetPair p.κ E (b.seed r y 1)) 0 := by
  intro f
  have U := b.driven r n ζ y hr hD hj hM hd
  have h0 : b.corrected E 0 = E := by simp [corrected,actualCorrectedMovingNormal]
  have ht : targetPair p.κ (b.V 0) (N p b.q)=0 := by
    rw [V,b.v0,(arc_velocity p b.q b.phase T).1,time_no_width]
  have H : HasDerivAt (b.corrected E) (targetPair p.κ E (vel p b.q b.d) • b.V 0) 0 :=
    corrected_deriv p.κ (b.V 0) (vel p b.q b.d) E
  constructor
  · unfold f
    rw [h0,U.1,pairR,hE,mul_zero,neg_zero,zero_div]
  · have D := ((pair_deriv p.κ H U.2).neg).div_const 2
    rw [U.1,h0,pairL,pairR,ht,mul_zero,mul_zero,zero_add,targetPair_add_right,pairR p.κ _ E (N p b.q),
      hE,mul_zero,add_zero,kick,pairR,pair_sub,pairR,pairR] at D
    convert D using 1
    ring

#print axioms driven
#print axioms projected
end Launch
end
end SAQG.Sections.Gravity.MaterialGramConnection.S09
