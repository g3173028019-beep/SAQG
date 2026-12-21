import Quiet9SpatialLab
import Rank9Body
import Quantum.MaterialExtrinsic

/-! Body derivatives on the same physical ring, in the conjugated Euler frame. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.Quiet9
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietMaterialReference hiding Tangent
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2200
attribute [local irreducible] movingLaboratory movingU movingInv


open SAQG.Quantum.MaterialExtrinsic (actual_J_angular_derivative)

theorem angular_rate (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    lieRate (movingU p) (movingInv p) d3 (atZ y 0) = rot p.θ (J y) := by
  have D := (analytic_z p y 0 hd hh).compact.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    y (dy 0 0 y) rfl
  change HasDerivAt (fun t => movingU p (atZ t 0)) (fderiv ℝ (movingU p) (atZ y 0) d3) y at D
  simp only [z_U,mul_zero] at D
  have e := D.unique ((actual_path_derivative y).differentiableAt.hasDerivAt.mul_const (G 0 p.θ 0))
  have h := moving_actual_inverse p (atZ y 0)
  rw [z_U,mul_zero] at h
  have inv : movingInv p (atZ y 0) = GInv 0 p.θ 0 * P0Inverse y := by
    calc
      _ = (movingInv p (atZ y 0) * (P0 y * G 0 p.θ 0)) * (GInv 0 p.θ 0 * P0Inverse y) := by
        rw [Matrix.mul_assoc,Matrix.mul_assoc (P0 y),← Matrix.mul_assoc (G 0 p.θ 0),
          G_inverse,Matrix.one_mul,(actual_inverse y).2,Matrix.mul_one]
      _ = _ := by rw [h,Matrix.one_mul]
  rw [lieRate,directionalRate,e,inv,rot,← actual_left_current]
  simp only [Matrix.mul_assoc]

private theorem read_angle (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2)
    (u : MovingInput) (W : ℝ → M3) (V : M3)
    (rate : ∀ t, lieRate (movingU p) (movingInv p) u (atZ t 0) = W t)
    (hW : HasDerivAt W V y) :
    (form p y d3 u).2 = V + (1/2:ℝ) • bracket (rot p.θ (J y)) (W y) := by
  have h := analytic_z p y 0 hd hh
  have D := (lieRate_analytic h.compact h.inverse u).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    y (dy 0 0 y) rfl
  let K := lieRate (movingU p) (movingInv p)
  change HasDerivAt (fun t => K u (atZ t 0)) (fderiv ℝ (K u) (atZ y 0) d3) y at D
  have E : (fun t => K u (atZ t 0)) = W := funext rate
  rw [E] at D
  change compactCovRate (K d3 (atZ y 0)) (K u (atZ y 0)) (fderiv ℝ (K u) (atZ y 0) d3) = _
  rw [D.unique hW, show K d3 (atZ y 0) = _ from angular_rate p y hd hh,
    show K u (atZ y 0) = _ from rate y]
  rfl

theorem compact_yy (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    (form p y d3 d3).2 = rot p.θ (bracket t3 (J y)) := by
  have D : HasDerivAt (fun t => rot p.θ (J t)) (rot p.θ (bracket t3 (J y))) y :=
    ((actual_J_angular_derivative y).const_mul (GInv 0 p.θ 0)).mul_const (G 0 p.θ 0)
  rw [read_angle p y hd hh d3 _ _ (fun t => angular_rate p t hd hh) D]
  simp [bracket]

theorem compact_y_mixed (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2)
    (u : MovingInput) (K : M3)
    (hr : ∀ t, lieRate (movingU p) (movingInv p) u (atZ t 0) = rot p.θ K) :
    (form p y d3 u).2 = rot p.θ ((-1/2:ℝ) • bracket K (J y)) := by
  rw [read_angle p y hd hh u _ _ hr (hasDerivAt_const y (rot p.θ K)),zero_add,
    rot_bracket,rot_smul,show bracket (J y) K = -(bracket K (J y)) by
      unfold bracket
      abel]
  simp [rot,neg_div]

#print axioms angular_rate
#print axioms compact_yy
#print axioms compact_y_mixed
end
end SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

