import Foundation.GaugedWZCompensator
import Foundation.VectorGaugeCut

/-! Variation of the verified local vector-gauge compensator with
respect to the connection on a particular oriented face. Adds its
actual local source to the previously verified fixed-auxiliary-metric
kinetic connection source. Not the full diagonal Gauss law. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem wedgeTrace_smul_left {ι : Type*} (r : ℝ) (H K : ι → Mat3) (a b : ι) :
    wedgeTrace (r • H) K a b = r • wedgeTrace H K a b := by
  simp only [wedgeTrace,pwTracePair,Pi.smul_apply,smul_mul_assoc,Matrix.trace_smul,smul_sub]

theorem wedgeTrace_smul_right {ι : Type*} (r : ℝ) (H K : ι → Mat3) (a b : ι) :
    wedgeTrace H (r • K) a b = r • wedgeTrace H K a b := by
  simp only [wedgeTrace,pwTracePair,Pi.smul_apply,mul_smul_comm,Matrix.trace_smul,smul_sub]

theorem adDirections_smul {ι : Type*} (G : SmoothSU3 E) (x : E) (r : ℝ) (H : ι → Mat3) :
    adDirections G x (r • H) = r • adDirections G x H := by
  funext a
  exact vectorAd_smul G x r (H a)

noncomputable def affineConnection (A H : ChartConnection E) (s : ℝ) : ChartConnection E :=
  fun x a => A x a+s • H x a

noncomputable def compensatorConnectionCurrent (U : SmoothSU3 E) (A : ChartConnection E)
    (x : E) : E → Mat3 :=
  current U x + gaugeRightCurrent U x + adDirections (inverseGauge U) x (A x) -
    adDirections U x (A x)

theorem compensatorConnectionCurrent_covariant_sum (U : SmoothSU3 E) (A : ChartConnection E)
    (x a : E) :
    compensatorConnectionCurrent U A x a =
      covariantCurrent A U x a + vectorAd U x (covariantCurrent A U x a) := by
  have h : invField U x * A x a * U.field x = vectorAd (inverseGauge U) x (A x a) := by
    unfold vectorAd
    rw [inverseGauge_invField]
    rfl
  simp only [covariantCurrent_split,h,vectorAd_sub,vectorAd_add,
    vectorAd_inverse_cancel, ← gaugeRightCurrent_is_ad]
  change current U x a+gaugeRightCurrent U x a+
    vectorAd (inverseGauge U) x (A x a)-vectorAd U x (A x a) = _
  abel

theorem compensator_connection_expand (U : SmoothSU3 E) (A H : ChartConnection E)
    (a b x : E) (s : ℝ) :
    gaugeBoundaryCompensator U (affineConnection A H s) a b x =
      gaugeBoundaryCompensator U A a b x +
        s • wedgeTrace (H x) (compensatorConnectionCurrent U A x) a b +
        (s*s) • wedgeTrace (H x) (adDirections (inverseGauge U) x (H x)) a b := by
  have he : affineConnection A H s x = A x + s • H x := rfl
  unfold gaugeBoundaryCompensator compensatorConnectionCurrent
  rw [he,adDirections_add,adDirections_smul]
  simp only [wedgeTrace_add_left,wedgeTrace_add_right,wedgeTrace_sub_right,
    wedgeTrace_smul_left,wedgeTrace_smul_right]
  rw [wedgeTrace_move_inverse U x (A x) (H x), wedgeTrace_swap (adDirections U x (A x)) (H x)]
  simp only [Complex.real_smul,Complex.ofReal_mul]
  ring

theorem compensator_re_connection_hasDerivAt (U : SmoothSU3 E) (A H : ChartConnection E)
    (a b x : E) :
    HasDerivAt (fun s : ℝ => (gaugeBoundaryCompensator U (affineConnection A H s) a b x).re)
      (wedgeTrace (H x) (compensatorConnectionCurrent U A x) a b).re 0 := by
  let f := (gaugeBoundaryCompensator U A a b x).re
  let p := (wedgeTrace (H x) (compensatorConnectionCurrent U A x) a b).re
  let q := (wedgeTrace (H x) (adDirections (inverseGauge U) x (H x)) a b).re
  have he : (fun s : ℝ => (gaugeBoundaryCompensator U (affineConnection A H s) a b x).re) =
      fun s : ℝ => f+s*p+(s*s)*q := by
    funext s
    rw [compensator_connection_expand,Complex.add_re,Complex.add_re,Complex.smul_re,Complex.smul_re]
    rfl
  rw [he]
  have d0 : HasDerivAt (fun _ : ℝ => f) 0 0 := hasDerivAt_const 0 f
  have d1 : HasDerivAt (fun t : ℝ => t*p) (1*p) 0 := (hasDerivAt_id (0:ℝ)).mul_const p
  have d2 : HasDerivAt (fun t : ℝ => (t*t)*q) ((1*0+0*1)*q) 0 :=
    ((hasDerivAt_id (0:ℝ)).mul (hasDerivAt_id (0:ℝ))).mul_const q
  have d : HasDerivAt (fun t : ℝ => f+t*p+(t*t)*q) (0+1*p+(1*0+0*1)*q) 0 :=
    (d0.add d1).add d2
  convert d using 1 <;> simp [p]

theorem compensator_re_timeConnection_hasDerivAt (U : SmoothSU3 E) (A H : ChartConnection E)
    (a b x : E) (hs : H x b = 0) :
    HasDerivAt (fun s : ℝ => (gaugeBoundaryCompensator U (affineConnection A H s) a b x).re)
      (-cutTracePair (compensatorConnectionCurrent U A x b) (H x a)) 0 := by
  have he : (wedgeTrace (H x) (compensatorConnectionCurrent U A x) a b).re =
      -cutTracePair (compensatorConnectionCurrent U A x b) (H x a) := by
    unfold wedgeTrace pwTracePair cutTracePair
    rw [hs,zero_mul,Matrix.trace_zero,sub_zero,neg_neg,Matrix.trace_mul_comm]
  rw [← he]
  exact compensator_re_connection_hasDerivAt U A H a b x

theorem covariantCurrent_affineConnection (U : SmoothSU3 E) (A H : ChartConnection E)
    (x a : E) (s : ℝ) :
    covariantCurrent (affineConnection A H s) U x a =
      covariantCurrent A U x a+s • connectionVariation U x (H x a) :=
  covariantCurrent_connection_expand A U x a s (H x a)

noncomputable def localFaceConnectionDensity (U : SmoothSU3 E) (A : ChartConnection E)
    (c : Sym2 ℝ) (w : ℝ) (a b x : E) : ℝ :=
  compactKineticDensity c (covariantCurrent A U x a) (covariantCurrent A U x b) -
    (3*w)*(gaugeBoundaryCompensator U A a b x).re

/-- Time-connection variation on an oriented boundary face, with
its spatial connection and auxiliary metric held fixed. The factor w
carries orientation, level/ℏ, and trace normalization. Includes
the local A-dependent topological term in addition to the kinetic
one, but not other carriers, sewn boundary data or a full Gauss law. -/
theorem localFace_timeConnection_source (U : SmoothSU3 E) (A H : ChartConnection E)
    (c : Sym2 ℝ) (w : ℝ) (a b x : E) (hs : H x b = 0) :
    HasDerivAt (fun s : ℝ => localFaceConnectionDensity U (affineConnection A H s) c w a b x)
      (cutTracePair (compactKineticConnectionSource U x c (covariantCurrent A U x a)
          (covariantCurrent A U x b) + (3*w) • compensatorConnectionCurrent U A x b)
        (H x a)) 0 := by
  let jt := covariantCurrent A U x a
  let js := covariantCurrent A U x b
  let K := compensatorConnectionCurrent U A x b
  let P := compactKineticConnectionSource U x c jt js
  have hsp (s : ℝ) : covariantCurrent (affineConnection A H s) U x b = js := by
    rw [covariantCurrent_affineConnection,hs]
    simp [connectionVariation,js]
  have he : (fun s : ℝ => localFaceConnectionDensity U (affineConnection A H s) c w a b x) =
      fun s : ℝ => compactKineticDensity c (jt+s • connectionVariation U x (H x a)) js -
        (3*w)*(gaugeBoundaryCompensator U (affineConnection A H s) a b x).re := by
    funext s
    unfold localFaceConnectionDensity
    rw [hsp,covariantCurrent_affineConnection]
  rw [he]
  have hkin : HasDerivAt (fun s : ℝ =>
      compactKineticDensity c (jt+s • connectionVariation U x (H x a)) js)
      (cutTracePair P (H x a)) 0 :=
    compactKineticConnection_firstVariation U x c jt js (H x a)
  have hC : HasDerivAt (fun s : ℝ =>
      (3*w)*(gaugeBoundaryCompensator U (affineConnection A H s) a b x).re)
      ((3*w)*(-cutTracePair K (H x a))) 0 :=
    (compensator_re_timeConnection_hasDerivAt U A H a b x hs).const_mul (3*w)
  have hD : HasDerivAt (fun s : ℝ =>
      compactKineticDensity c (jt+s • connectionVariation U x (H x a)) js -
        (3*w)*(gaugeBoundaryCompensator U (affineConnection A H s) a b x).re)
      (cutTracePair P (H x a) - (3*w)*(-cutTracePair K (H x a))) 0 := hkin.sub hC
  change HasDerivAt _ (cutTracePair (P+(3*w) • K) (H x a)) 0
  rw [cutTracePair_add_left,cutTracePair_smul_left]
  convert hD using 1 <;> ring

end SAQG.Foundation.WessZumino
