import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Original §28 finite memory and independent calibrated null-beacon readings.
Both runs are evaluated on the same incoming-labelled actual rectangle; mixed
derivatives are derivative predicates on functions, not supplied finite integrals. -/
namespace SAQG.Sections.Gravity.Collision
open MeasureTheory Set
open scoped Interval
noncomputable section

structure CutRectangle where
  u0 : ℝ
  u1 : ℝ
  v0 : ℝ
  v1 : ℝ
  u_nonempty : u0≤u1
  v_nonempty : v0≤v1

def CutRectangle.integrate (R : CutRectangle) (f : ℝ→ℝ→ℝ) : ℝ :=
  ∫ u in R.u0..R.u1, ∫ v in R.v0..R.v1, f u v

def CutRectangle.corner (R : CutRectangle) (f : ℝ→ℝ→ℝ) : ℝ :=
  f R.u1 R.v1+f R.u0 R.v0-f R.u1 R.v0-f R.u0 R.v1

/-- Actual independent one-dimensional derivatives of a field and its first
u derivative on a regular rectangle. Local regularity of the second jet
is recorded as integrability on each sampled slice. -/
structure MixedJet (R : CutRectangle) (f fu fuv : ℝ→ℝ→ℝ) : Prop where
  u : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,
    HasDerivAt (fun s=>f s v) (fu u v) u
  v : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,
    HasDerivAt (fu u) (fuv u v) v
  integrable_v : ∀ u∈Icc R.u0 R.u1,IntervalIntegrable (fuv u) volume R.v0 R.v1
  integrable_edge : IntervalIntegrable (fun u=>fu u R.v1-fu u R.v0) volume R.u0 R.u1

theorem actual_rectangle_mixed_ftc (R : CutRectangle) (f fu fuv : ℝ→ℝ→ℝ)
    (J : MixedJet R f fu fuv) :
    R.integrate fuv=R.corner f := by
  unfold CutRectangle.integrate CutRectangle.corner
  have E (u : ℝ) (U : u∈[[R.u0,R.u1]]) :
      (∫ v in R.v0..R.v1,fuv u v)=fu u R.v1-fu u R.v0 := by
    rw [uIcc_of_le R.u_nonempty] at U
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v V=>J.v u U v (by simpa only [uIcc_of_le R.v_nonempty] using V))
      (J.integrable_v u U)
  rw [intervalIntegral.integral_congr E]
  have C (u : ℝ) (U : u∈[[R.u0,R.u1]]) :
      HasDerivAt (fun s=>f s R.v1-f s R.v0) (fu u R.v1-fu u R.v0) u := by
    rw [uIcc_of_le R.u_nonempty] at U
    exact (J.u u U R.v1 ⟨R.v_nonempty,le_rfl⟩).sub
      (J.u u U R.v0 ⟨le_rfl,R.v_nonempty⟩)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt C J.integrable_edge]
  ring

/-- Same incoming clock labels and matching data on the two entering sides;
there is no independent matching assumption on the actual late cut. -/
structure SameIncoming (R : CutRectangle) (S P : ℝ→ℝ→ℝ) : Prop where
  low_u : ∀ v∈Icc R.v0 R.v1,S R.u0 v=P R.u0 v
  low_v : ∀ u∈Icc R.u0 R.u1,S u R.v0=P u R.v0

theorem actual_same_incoming_corner_difference (R : CutRectangle) (S P : ℝ→ℝ→ℝ)
    (C : SameIncoming R S P) :
    R.corner S-R.corner P=S R.u1 R.v1-P R.u1 R.v1 := by
  unfold CutRectangle.corner
  rw [C.low_u _ ⟨le_rfl,R.v_nonempty⟩,C.low_u _ ⟨R.v_nonempty,le_rfl⟩,
    C.low_v _ ⟨R.u_nonempty,le_rfl⟩]
  ring

/-- Charge readout for both runs with a possible uncompensated potential.
The fixed V functions are the actual e^(2σ)U(r), not an additive fitted offset. -/
theorem actual_charge_memory_with_potential (R : CutRectangle)
    (X : ℝ→ℝ) (rS rP S_u P_u J V_S V_P : ℝ→ℝ→ℝ)
    (IS : MixedJet R (fun u v=>X (rS u v)) S_u (fun u v=>J u v/2-V_S u v/2))
    (IP : MixedJet R (fun u v=>X (rP u v)) P_u (fun u v=> -V_P u v/2))
    (C : SameIncoming R (fun u v=>X (rS u v)) (fun u v=>X (rP u v))) :
    X (rS R.u1 R.v1)-X (rP R.u1 R.v1)=
      R.integrate (fun u v=>J u v/2-V_S u v/2)-R.integrate (fun u v=> -V_P u v/2) := by
  rw [actual_rectangle_mixed_ftc _ _ _ _ IS,actual_rectangle_mixed_ftc _ _ _ _ IP]
  exact (actual_same_incoming_corner_difference _ _ _ C).symm

theorem actual_integrated_charge_memory (R : CutRectangle)
    (X : ℝ→ℝ) (rS rP S_u P_u J : ℝ→ℝ→ℝ)
    (IS : MixedJet R (fun u v=>X (rS u v)) S_u (fun u v=>J u v/2))
    (IP : MixedJet R (fun u v=>X (rP u v)) P_u (fun _ _=>0))
    (C : SameIncoming R (fun u v=>X (rS u v)) (fun u v=>X (rP u v))) :
    X (rS R.u1 R.v1)-X (rP R.u1 R.v1)=R.integrate J/2 := by
  have S := actual_rectangle_mixed_ftc _ _ _ _ IS
  have P := actual_rectangle_mixed_ftc _ _ _ _ IP
  have M := actual_same_incoming_corner_difference _ _ _ C
  have Z : R.integrate (fun _ _=>0)=0 := by simp [CutRectangle.integrate]
  have E : R.integrate (fun u v=>J u v/2)=R.integrate J/2 := by
    simp only [CutRectangle.integrate,intervalIntegral.integral_div]
  linarith

/-- Both bona-fide beacon rates are evaluated on the same late v-cut.
The rate is already fixed by its unchanged early calibration, rather than
by an extra normalization fitted at late times. -/
def beaconRate (σ : ℝ→ℝ→ℝ) (u v : ℝ) : ℝ := Real.exp (2*σ u v)
def beaconComparison (R : CutRectangle) (S P : ℝ→ℝ→ℝ) : ℝ :=
  -Real.log (beaconRate S R.u1 R.v1/beaconRate P R.u1 R.v1)

theorem actual_positive_affine_beacon_log (R : CutRectangle) (S P : ℝ→ℝ→ℝ) :
    beaconComparison R S P = -2*(S R.u1 R.v1-P R.u1 R.v1) := by
  unfold beaconComparison beaconRate
  rw [←Real.exp_sub,Real.log_exp]
  ring

/-- Integration of the genuine field identity (2σ+Φ)uv=-w Xuv, with zero
mixed stress in the split preparation, delivers the area/bulk readout.
The names rS and rP are the same area histories as in charge memory. -/
theorem actual_finite_beacon_area_bulk (R : CutRectangle)
    (Φ w : ℝ→ℝ) (rS rP σS σP S_u P_u J : ℝ→ℝ→ℝ)
    (IS : MixedJet R (fun u v=>2*σS u v+Φ (rS u v)) S_u
      (fun u v=> -(w (rS u v)*J u v)/2))
    (IP : MixedJet R (fun u v=>2*σP u v+Φ (rP u v)) P_u (fun _ _=>0))
    (C : SameIncoming R (fun u v=>2*σS u v+Φ (rS u v))
      (fun u v=>2*σP u v+Φ (rP u v))) :
    beaconComparison R σS σP =
      Φ (rS R.u1 R.v1)-Φ (rP R.u1 R.v1)+R.integrate (fun u v=>w (rS u v)*J u v)/2 := by
  have S := actual_rectangle_mixed_ftc _ _ _ _ IS
  have P := actual_rectangle_mixed_ftc _ _ _ _ IP
  have M := actual_same_incoming_corner_difference _ _ _ C
  have Z : R.integrate (fun _ _=>0)=0 := by simp [CutRectangle.integrate]
  have E : R.integrate (fun u v=> -(w (rS u v)*J u v)/2)=
      -(R.integrate (fun u v=>w (rS u v)*J u v))/2 := by
    simp only [CutRectangle.integrate,intervalIntegral.integral_div,intervalIntegral.integral_neg]
  rw [actual_positive_affine_beacon_log]
  linarith

#print axioms actual_rectangle_mixed_ftc
#print axioms actual_charge_memory_with_potential
#print axioms actual_integrated_charge_memory
#print axioms actual_positive_affine_beacon_log
#print axioms actual_finite_beacon_area_bulk
end
end SAQG.Sections.Gravity.Collision
