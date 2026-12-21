import Gravity.MaterialQuietActualAngular
import Quantum.MaterialPhaseBounds

/-! Original projected moving-rank input: actual compact covariant
angular rates of the quiet E1 slip and E2 normalized phase fields.
The proper frame is the same native Maurer--Cartan body frame as the
actual induced metric, not an independently chosen rotation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Matrix Set Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection

open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialExtrinsic
open SAQG.Quantum.MaterialPhaseBounds
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets

def actualRingMiddleBody (p : ChartParameters) (K : M3) : M3 :=
  GInv 0 p.θ 0*K*G 0 p.θ 0

def actualQuietRingAngularCurrent (p : ChartParameters) (y : ℝ) : M3 :=
  lieRate (movingU p) (movingInv p) (nativeQuietDirection 0 0 0 1) ((0,0,0,y),0)

def actualRingSlipCompact (p : ChartParameters) (y : ℝ) : M3 :=
  actualRingMiddleBody p ((-2/p.d^2:ℝ) • J y)

def actualRingPhaseCompact (p : ChartParameters) (_ : ℝ) : M3 :=
  actualRingMiddleBody p (normalizedPhaseCurrent p.d p.κ p.θ)

theorem original_actual_quiet_ring_body_angular_current
    (p : ChartParameters) (y : ℝ)
    (hU : AnalyticAt ℝ (movingU p) ((0,0,0,y),0)) :
    actualQuietRingAngularCurrent p y = actualRingMiddleBody p (J y) := by
  have b : literalQuietB p 0 0=G 0 p.θ 0 := by
    simp [literalQuietB,centralSource,axialSource,cx,cz,f,Z,E]
  have H := literal_quiet_inv_body p 0 0 0 y
  rw [b] at H
  have E : movingInv p ((0,0,0,y),0)*P0 y=GInv 0 p.θ 0 := by
    calc
      _ = (movingInv p ((0,0,0,y),0)*P0 y)*(G 0 p.θ 0*GInv 0 p.θ 0) := by
        rw [G_inverse 0 p.θ 0,Matrix.mul_one]
      _ = _ := by rw [←Matrix.mul_assoc,H,Matrix.one_mul]
  rw [actualQuietRingAngularCurrent,literal_quiet_angular_body p 0 0 0 y hU,b,E]
  rfl

private theorem middle_body_bracket (p : ChartParameters) (X Y : M3) :
    bracket (actualRingMiddleBody p X) (actualRingMiddleBody p Y)=
      actualRingMiddleBody p (bracket X Y) := by
  let B := G 0 p.θ 0
  let C := GInv 0 p.θ 0
  have H : B*C=1 := G_inverse 0 p.θ 0
  change (C*X*B)*(C*Y*B)-(C*Y*B)*(C*X*B)=C*(X*Y-Y*X)*B
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [←Matrix.mul_assoc B C (Y*B),H,Matrix.one_mul,
    ←Matrix.mul_assoc B C (X*B),H,Matrix.one_mul]

private theorem bracket_same_scalar (J0 : M3) (a : ℝ) : bracket J0 (a • J0)=0 := by
  unfold bracket
  rw [Matrix.mul_smul,Matrix.smul_mul,sub_self]

private theorem body_const_derivative (G Gi : M3) (c : ℝ) {f : ℝ→M3}
    {f' : M3} {y : ℝ} (hf : HasDerivAt f f' y) :
    HasDerivAt (fun t=>Gi*(c • f t)*G) (Gi*(c • f')*G) y := by
  have H := ((hf.const_smul c).const_mul Gi).mul_const G
  exact H

/-- Exact compact part of ∇_y E1, including the fact that its compact
connection commutator vanishes since E1's body slip is proportional
to the same true J. -/
theorem original_actual_ring_slip_covariant_angular_rate
    (p : ChartParameters) (y : ℝ)
    (hU : AnalyticAt ℝ (movingU p) ((0,0,0,y),0)) :
    compactCovRate (actualQuietRingAngularCurrent p y) (actualRingSlipCompact p y)
      (deriv (actualRingSlipCompact p) y) =
      actualRingMiddleBody p ((-2/p.d^2:ℝ) • opVelocity J y) := by
  have D : HasDerivAt (actualRingSlipCompact p)
      (actualRingMiddleBody p ((-2/p.d^2:ℝ) • opVelocity J y)) y := by
    let dJ := opVelocity J y
    have h : HasDerivAt J dJ y := by
      have D0 := actual_J_angular_derivative y
      exact D0.congr_deriv D0.deriv.symm
    change HasDerivAt (fun t=>GInv 0 p.θ 0*((-2/p.d^2:ℝ) • J t)*G 0 p.θ 0)
      (GInv 0 p.θ 0*((-2/p.d^2:ℝ) • dJ)*G 0 p.θ 0) y
    exact body_const_derivative (G 0 p.θ 0) (GInv 0 p.θ 0) (-2/p.d^2) h
  let P := actualRingMiddleBody p ((-2/p.d^2:ℝ) • opVelocity J y)
  have b0 : bracket (actualQuietRingAngularCurrent p y) (actualRingSlipCompact p y)=0 := by
    calc
      _ = bracket (actualRingMiddleBody p (J y)) (actualRingMiddleBody p ((-2/p.d^2:ℝ) • J y)) :=
        congrArg (fun X : M3=>bracket X (actualRingSlipCompact p y))
          (original_actual_quiet_ring_body_angular_current p y hU)
      _ = actualRingMiddleBody p (bracket (J y) ((-2/p.d^2:ℝ) • J y)) :=
        middle_body_bracket p _ _
      _ = actualRingMiddleBody p 0 := congrArg (actualRingMiddleBody p) (bracket_same_scalar _ _)
      _ = 0 := by simp [actualRingMiddleBody]
  change deriv (actualRingSlipCompact p) y +
    (1/2:ℝ) • bracket (actualQuietRingAngularCurrent p y) (actualRingSlipCompact p y) = P
  exact (congrArg₂ (fun X Z : M3=>X+(1/2:ℝ) • Z) D.deriv b0).trans (by simp [P])

/-- Exact compact part of ∇_y E2, where the constant phase body has
no ordinary y-derivative but its genuine target connection remains. -/
theorem original_actual_ring_phase_covariant_angular_rate
    (p : ChartParameters) (y : ℝ)
    (hU : AnalyticAt ℝ (movingU p) ((0,0,0,y),0)) :
    compactCovRate (actualQuietRingAngularCurrent p y) (actualRingPhaseCompact p y)
      (deriv (actualRingPhaseCompact p) y) =
      (1/2:ℝ) • actualRingMiddleBody p (bracket (J y) (normalizedPhaseCurrent p.d p.κ p.θ)) := by
  rw [compactCovRate, original_actual_quiet_ring_body_angular_current p y hU,
    actualRingPhaseCompact,middle_body_bracket]
  change deriv (fun _ : ℝ=>actualRingMiddleBody p (normalizedPhaseCurrent p.d p.κ p.θ)) y + _ = _
  exact (congrArg (fun X : M3=> X + (1/2:ℝ) • actualRingMiddleBody p
    (bracket (J y) (normalizedPhaseCurrent p.d p.κ p.θ)))
    (hasDerivAt_const y (actualRingMiddleBody p (normalizedPhaseCurrent p.d p.κ p.θ))).deriv).trans
      (zero_add _)

#print axioms original_actual_quiet_ring_body_angular_current
#print axioms original_actual_ring_slip_covariant_angular_rate
#print axioms original_actual_ring_phase_covariant_angular_rate
end SAQG.Sections.Gravity.MaterialGramConnection
