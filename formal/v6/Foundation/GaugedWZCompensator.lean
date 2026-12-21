import Foundation.PolyakovWiegmann

/-! The actual local connection-dependent vector-gauge compensator.
Convention A' = Ad_G A−dG G⁻¹, Ω=tr(j³). With r=dU U⁻¹ and
C=tr[A∧(j+r)+A∧U⁻¹AU], the exact shift of C is minus the
Polyakov--Wiegmann conjugation two-form. This is a local trace
representative, not the choice of boundary trivialization, period
normalization, or the coupled sewn gauge equations. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def wedgeTrace {ι : Type*} (L R : ι → Mat3) (a b : ι) : ℂ :=
  pwTracePair (L a) (R b) - pwTracePair (L b) (R a)

theorem wedgeTrace_swap {ι : Type*} (L R : ι → Mat3) (a b : ι) :
    wedgeTrace L R a b = -wedgeTrace R L a b := by
  unfold wedgeTrace pwTracePair
  rw [Matrix.trace_mul_comm (R a) (L b),Matrix.trace_mul_comm (R b) (L a)]
  ring

theorem wedgeTrace_add_left {ι : Type*} (L R S : ι → Mat3) (a b : ι) :
    wedgeTrace (L+R) S a b = wedgeTrace L S a b + wedgeTrace R S a b := by
  simp only [wedgeTrace,pwTracePair,Pi.add_apply,add_mul,Matrix.trace_add]
  ring

theorem wedgeTrace_add_right {ι : Type*} (L R S : ι → Mat3) (a b : ι) :
    wedgeTrace L (R+S) a b = wedgeTrace L R a b + wedgeTrace L S a b := by
  simp only [wedgeTrace,pwTracePair,Pi.add_apply,mul_add,Matrix.trace_add]
  ring

theorem wedgeTrace_sub_left {ι : Type*} (L R S : ι → Mat3) (a b : ι) :
    wedgeTrace (L-R) S a b = wedgeTrace L S a b - wedgeTrace R S a b := by
  simp only [wedgeTrace,pwTracePair,Pi.sub_apply,sub_mul,Matrix.trace_sub]
  ring

theorem wedgeTrace_sub_right {ι : Type*} (L R S : ι → Mat3) (a b : ι) :
    wedgeTrace L (R-S) a b = wedgeTrace L R a b - wedgeTrace L S a b := by
  simp only [wedgeTrace,pwTracePair,Pi.sub_apply,mul_sub,Matrix.trace_sub]
  ring

theorem wedgeTrace_neg_right {ι : Type*} (L R : ι → Mat3) (a b : ι) :
    wedgeTrace L (-R) a b = -wedgeTrace L R a b := by
  simp only [wedgeTrace,pwTracePair,Pi.neg_apply,mul_neg,Matrix.trace_neg]
  ring

noncomputable def adDirections {ι : Type*} (G : SmoothSU3 E) (x : E) (K : ι → Mat3) : ι → Mat3 :=
  fun a => vectorAd G x (K a)

theorem adDirections_add {ι : Type*} (G : SmoothSU3 E) (x : E) (K L : ι → Mat3) :
    adDirections G x (K+L) = adDirections G x K + adDirections G x L := by
  funext a
  exact vectorAd_add G x (K a) (L a)

theorem adDirections_sub {ι : Type*} (G : SmoothSU3 E) (x : E) (K L : ι → Mat3) :
    adDirections G x (K-L) = adDirections G x K - adDirections G x L := by
  funext a
  exact vectorAd_sub G x (K a) (L a)

theorem wedgeTrace_adDirections {ι : Type*} (G : SmoothSU3 E) (x : E)
    (K L : ι → Mat3) (a b : ι) :
    wedgeTrace (adDirections G x K) (adDirections G x L) a b = wedgeTrace K L a b := by
  simp only [adDirections,wedgeTrace,pwTracePair,← vectorAd_mul,vectorAd_trace]

theorem vectorAd_inverse_cancel (U : SmoothSU3 E) (x : E) (M : Mat3) :
    vectorAd U x (vectorAd (inverseGauge U) x M) = M := by
  unfold vectorAd
  rw [inverseGauge_invField]
  change U.field x * (invField U x * M * U.field x) * invField U x = M
  simp only [mul_assoc,invField_right,mul_one]
  rw [← mul_assoc (U.field x) (invField U x),invField_right,one_mul]

theorem vectorAd_inverse_cancel' (U : SmoothSU3 E) (x : E) (M : Mat3) :
    vectorAd (inverseGauge U) x (vectorAd U x M) = M := by
  unfold vectorAd
  rw [inverseGauge_invField]
  change invField U x * (U.field x * M * invField U x) * U.field x = M
  simp only [mul_assoc,invField_left,mul_one]
  rw [← mul_assoc (invField U x) (U.field x),invField_left,one_mul]

theorem adDirections_inverse_cancel {ι : Type*} (U : SmoothSU3 E) (x : E) (K : ι → Mat3) :
    adDirections U x (adDirections (inverseGauge U) x K) = K :=
  funext (fun a => vectorAd_inverse_cancel U x (K a))

theorem adDirections_inverse_cancel' {ι : Type*} (U : SmoothSU3 E) (x : E) (K : ι → Mat3) :
    adDirections (inverseGauge U) x (adDirections U x K) = K :=
  funext (fun a => vectorAd_inverse_cancel' U x (K a))

theorem wedgeTrace_move_inverse {ι : Type*} (U : SmoothSU3 E) (x : E)
    (K L : ι → Mat3) (a b : ι) :
    wedgeTrace K (adDirections (inverseGauge U) x L) a b =
      wedgeTrace (adDirections U x K) L a b := by
  rw [← wedgeTrace_adDirections U x K,adDirections_inverse_cancel]

theorem gaugeBoundaryCompensator_algebra {ι : Type*} (U : SmoothSU3 E) (x : E)
    (A L j r : ι → Mat3) (a b : ι) :
    wedgeTrace (A-L) ((j+adDirections (inverseGauge U) x L-L) + (r+L-adDirections U x L)) a b +
      wedgeTrace (A-L) (adDirections (inverseGauge U) x (A-L)) a b =
    wedgeTrace A (j+r) a b + wedgeTrace A (adDirections (inverseGauge U) x A) a b -
      (wedgeTrace L (j+r) a b + wedgeTrace L (adDirections (inverseGauge U) x L) a b) := by
  have h :
      (j+adDirections (inverseGauge U) x L-L) + (r+L-adDirections U x L) =
        (j+r) + (adDirections (inverseGauge U) x L-adDirections U x L) := by abel
  rw [h,adDirections_sub]
  simp only [wedgeTrace_sub_left,wedgeTrace_add_right,wedgeTrace_sub_right]
  have hW : wedgeTrace L (adDirections U x L) a b =
      -wedgeTrace L (adDirections (inverseGauge U) x L) a b := by
    rw [wedgeTrace_swap L (adDirections U x L), wedgeTrace_move_inverse]
  rw [wedgeTrace_move_inverse U x L A,wedgeTrace_swap (adDirections U x L) A,hW]
  ring

theorem vectorGauge_left_oldFrame (G U : SmoothSU3 E) (x a : E) :
    current (vectorGauge G U) x a =
      vectorAd G x (current U x a + vectorAd (inverseGauge U) x (current G x a) -
        current G x a) := by
  rw [ordinaryCurrent_vectorGauge,vectorGauge_inverse,gaugeRightCurrent_is_ad G x a,
    ← vectorAd_comm,← vectorAd_mul,← vectorAd_add]
  have h (M : Mat3) : invField U x * comm M (U.field x) =
      vectorAd (inverseGauge U) x M - M := by
    unfold comm vectorAd
    rw [inverseGauge_invField,mul_sub, ← mul_assoc, ← mul_assoc,invField_left,one_mul]
    rfl
  rw [h, ← add_sub_assoc]

theorem vectorGauge_right_oldFrame (G U : SmoothSU3 E) (x a : E) :
    gaugeRightCurrent (vectorGauge G U) x a =
      vectorAd G x (gaugeRightCurrent U x a + current G x a -
        vectorAd U x (current G x a)) := by
  conv_lhs => unfold gaugeRightCurrent
  change dM (fun y => vectorAd G y (U.field y)) x a * invField (vectorGauge G U) x = _
  rw [vectorAd_derivative G U.field x a (U.smooth.differentiable (by decide) x),
    vectorGauge_inverse,gaugeRightCurrent_is_ad G x a,← vectorAd_comm,
    ← vectorAd_add,← vectorAd_mul]
  have h (M : Mat3) : comm M (U.field x) * invField U x =
      M - vectorAd U x M := by
    unfold comm vectorAd
    rw [sub_mul,mul_assoc M,invField_right,mul_one]
  rw [add_mul,h, ← add_sub_assoc]
  rfl

theorem vectorGauge_inverse_adDirections {ι : Type*} (G U : SmoothSU3 E) (x : E) (K : ι → Mat3) :
    adDirections (inverseGauge (vectorGauge G U)) x (adDirections G x K) =
      adDirections G x (adDirections (inverseGauge U) x K) := by
  funext a
  unfold adDirections
  calc
    _ = vectorAd G x (invField U x) * vectorAd G x (K a) * vectorAd G x (U.field x) := by
      conv_lhs => unfold vectorAd
      rw [inverseGauge_invField]
      change invField (vectorGauge G U) x * vectorAd G x (K a) *
        vectorAd G x (U.field x) = _
      rw [vectorGauge_inverse]
    _ = vectorAd G x (invField U x * K a * U.field x) := by
      symm
      rw [vectorAd_mul G x (invField U x * K a) (U.field x),
        vectorAd_mul G x (invField U x) (K a)]
    _ = _ := by
      have h : invField U x * K a * U.field x = vectorAd (inverseGauge U) x (K a) := by
        unfold vectorAd
        rw [inverseGauge_invField]
        rfl
      rw [h]

theorem pwTwoForm_conjugation_sum (G U : SmoothSU3 E) (a b x : E) :
    pwTwoForm G U a b x + pwTwoForm (smoothProduct G U) (inverseGauge G) a b x =
      wedgeTrace (current G x) (current U x + gaugeRightCurrent U x) a b +
      wedgeTrace (current G x) (adDirections (inverseGauge U) x (current G x)) a b := by
  let L := current G x
  let j := current U x
  let r := gaugeRightCurrent U x
  have h1 : current (smoothProduct G U) x = adDirections (inverseGauge U) x (L+r) :=
    funext (current_smoothProduct G U x)
  have h2 : gaugeRightCurrent (inverseGauge G) x = -L :=
    funext (gaugeRightCurrent_inverse G x)
  have hr : r = adDirections U x j :=
    funext (gaugeRightCurrent_is_ad U x)
  change wedgeTrace L r a b +
    wedgeTrace (current (smoothProduct G U) x) (gaugeRightCurrent (inverseGauge G) x) a b = _
  rw [h1,h2,wedgeTrace_neg_right,wedgeTrace_swap (adDirections (inverseGauge U) x (L+r)) L,
    neg_neg,adDirections_add,wedgeTrace_add_right,wedgeTrace_add_right]
  rw [show adDirections (inverseGauge U) x r = j by rw [hr,adDirections_inverse_cancel']]
  change _ = wedgeTrace L j a b + wedgeTrace L r a b +
    wedgeTrace L (adDirections (inverseGauge U) x L) a b
  ring

noncomputable def gaugeBoundaryCompensator (U : SmoothSU3 E) (A : ChartConnection E)
    (a b x : E) : ℂ :=
  wedgeTrace (A x) (current U x + gaugeRightCurrent U x) a b +
    wedgeTrace (A x) (adDirections (inverseGauge U) x (A x)) a b

/-- Exact connection correction shift with the same signs as the
verified ordinary Polyakov--Wiegmann conjugation identity. -/
theorem gaugeBoundaryCompensator_shift (G U : SmoothSU3 E) (A : ChartConnection E) (a b x : E) :
    gaugeBoundaryCompensator (vectorGauge G U) (gaugeConnection G A) a b x -
      gaugeBoundaryCompensator U A a b x =
      -(pwTwoForm G U a b x + pwTwoForm (smoothProduct G U) (inverseGauge G) a b x) := by
  let L := current G x
  let j := current U x
  let r := gaugeRightCurrent U x
  have hA : gaugeConnection G A x = adDirections G x (A x-L) := by
    funext v
    change vectorAd G x (A x v) - gaugeRightCurrent G x v = vectorAd G x (A x v - L v)
    rw [vectorAd_sub,gaugeRightCurrent_is_ad G]
  have hj : current (vectorGauge G U) x =
      adDirections G x (j+adDirections (inverseGauge U) x L-L) :=
    funext (vectorGauge_left_oldFrame G U x)
  have hr : gaugeRightCurrent (vectorGauge G U) x =
      adDirections G x (r+L-adDirections U x L) :=
    funext (vectorGauge_right_oldFrame G U x)
  unfold gaugeBoundaryCompensator
  rw [hA,hj,hr,← adDirections_add,vectorGauge_inverse_adDirections,
    wedgeTrace_adDirections,wedgeTrace_adDirections,gaugeBoundaryCompensator_algebra,
    pwTwoForm_conjugation_sum]
  change (_ - (wedgeTrace (A x) (j+r) a b +
      wedgeTrace (A x) (adDirections (inverseGauge U) x (A x)) a b)) = _
  ring

end SAQG.Foundation.WessZumino
