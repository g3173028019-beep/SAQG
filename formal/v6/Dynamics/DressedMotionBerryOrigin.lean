import Dynamics.DressedMotionBerryCalculus
import Dynamics.DressedMotionCurvature

/-! Identification of the actual differential curvature on the
three signed loads with the native projected first-order motion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000
open Matrix SAQG.Quantum
open scoped Matrix Matrix.Norms.L2Operator Topology ContDiff
namespace SAQG.Full.Dynamics

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "R" => MountedSignedCoordinate
local notation "K" => Matrix Copy Copy ℝ
local notation "B" => Matrix (ι×Copy) Copy ℝ

theorem actualSignedMountedPort_zero (S : SpectralPort ι) :
    actualSignedMountedPort S 0=actualDressedOctetPort S 0 0 0 := by
  simp [actualSignedMountedPort]

theorem actual_signed_mounted_fderiv_origin (S : SpectralPort ι) (X : R) :
    fderiv ℝ (actualSignedMountedPort S) 0 X=actualMountedPortVelocity S (X 0) (X 1) (X 2) := by
  have hL : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const X
  have hV := (actual_signed_mounted_port_analytic S 0).differentiableAt.hasFDerivAt
  have hD := hV.comp_hasDerivAt_of_eq 0 hL (by simp)
  have he : (fun t : ℝ => actualSignedMountedPort S (t • X))=
      fun t => actualDressedOctetPort S (t*(X 0)) (t*(X 1)) (t*(X 2)) := by
    funext t
    simp [actualSignedMountedPort,PiLp.smul_apply,smul_eq_mul]
  have hh := hD.deriv
  change deriv (fun t : ℝ => actualSignedMountedPort S (t • X)) 0=_
    at hh
  rw [he] at hh
  exact hh.symm

theorem actual_signed_mounted_berry_curvature_origin (S : SpectralPort ι) (X Y : R) :
    mountedBerryCurvature (actualSignedMountedPort S) 0 X Y=
      actualMountTransverseVariance S •
        (Gr (X 0) (X 1) (X 2)*Gr (Y 0) (Y 1) (Y 2)-
          Gr (Y 0) (Y 1) (Y 2)*Gr (X 0) (X 1) (X 2)) := by
  have hF := actual_signed_mounted_berry_projection S 0 X Y
  dsimp only at hF
  rw [hF,actualSignedMountedPort_zero,actual_signed_mounted_fderiv_origin,
    actual_signed_mounted_fderiv_origin]
  exact actual_dressed_mount_curvature_at_origin S (X 0) (X 1) (X 2) (Y 0) (Y 1) (Y 2)

theorem actual_signed_mounted_berry_trace_origin (S : SpectralPort ι) (X Y : R) :
    trace (mountedBerryCurvature (actualSignedMountedPort S) 0 X Y)=0 := by
  rw [actual_signed_mounted_berry_curvature_origin,Matrix.trace_smul,Matrix.trace_sub,
    Matrix.trace_mul_comm (Gr (X 0) (X 1) (X 2)) (Gr (Y 0) (Y 1) (Y 2)),sub_self,smul_zero]

#print axioms actual_signed_mounted_fderiv_origin
#print axioms actual_signed_mounted_berry_curvature_origin
#print axioms actual_signed_mounted_berry_trace_origin
end SAQG.Full.Dynamics
