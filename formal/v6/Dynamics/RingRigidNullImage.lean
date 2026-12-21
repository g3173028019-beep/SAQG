import Dynamics.RingPropagatingProperTime
import Dynamics.RingWindingPhase

/-! The rigid one-mass null read on the actual finite image series:
all nonzero windings vanish, while the zero winding retains the
infinite-line reciprocal mass. -/
noncomputable section
open MeasureTheory Set intervalIntegral
namespace SAQG.Full.Dynamics

def ringRigidNullImage (m l θ : ℝ) (h w : ℤ) : ℝ :=
  ∫ t, (Real.cos ((w:ℝ)*θ)*Real.exp (-ringRadius w l t)) *
    (∫ u in (0:ℝ)..1, windingPairWeight m m t 0 u *
      Real.cos (((w*h:ℤ):ℝ)*(2*Real.pi)*u)) ∂ringTime

theorem ring_rigid_null_winding_zero (m l θ : ℝ) (h w : ℤ)
    (hh : h ≠ 0) (hw : w ≠ 0) :
    ringRigidNullImage m l θ h w = 0 := by
  unfold ringRigidNullImage
  simp_rw [rigid_winding_null_vanishes m _ (w*h) (mul_ne_zero hw hh),mul_zero,integral_zero]

theorem ring_rigid_null_zero_winding (m l θ : ℝ) (h : ℤ) (hm : 0 < m) :
    ringRigidNullImage m l θ h 0 = 1/m := by
  have e (t u : ℝ) : windingPairWeight m m t 0 u = Real.exp (-m*t) := by
    unfold windingPairWeight mixedWindingMass
    congr 1
    ring
  have he : ringRigidNullImage m l θ h 0 = ∫ t, (t^0:ℝ)*Real.exp (-m*t) ∂ringTime := by
    unfold ringRigidNullImage
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t
    simp [ringRadius,e]
  rw [he,ring_zero_winding_moment m hm 0]
  norm_num

theorem ring_rigid_null_image_series (m l θ : ℝ) (h : ℤ) (hm : 0 < m) (hh : h ≠ 0) :
    (∑' w : ℤ, ringRigidNullImage m l θ h w) = 1/m := by
  classical
  have e (w : ℤ) : ringRigidNullImage m l θ h w = if w=0 then 1/m else 0 := by
    split
    · next hw => subst w; exact ring_rigid_null_zero_winding m l θ h hm
    · next hw => exact ring_rigid_null_winding_zero m l θ h w hh hw
  simp_rw [e]
  simp

#print axioms ring_rigid_null_image_series
end SAQG.Full.Dynamics
