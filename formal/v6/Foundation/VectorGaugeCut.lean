import Foundation.VectorGaugeCurrent
import Foundation.Microgeometry
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Gauge-invariant ribbon load and the fixed-auxiliary-metric kinetic
piece of the cut momentum and connection source. The overall trace
convention can be absorbed in κ. This is not the WZ contribution to
the momentum, the full gauge equation, nor Gauss-compatible sewing. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def cutTracePair (M N : Mat3) : ℝ := - (Matrix.trace (M*N)).re

theorem cutTracePair_comm (M N : Mat3) : cutTracePair M N = cutTracePair N M := by
  unfold cutTracePair
  rw [Matrix.trace_mul_comm]

theorem cutTracePair_add_left (M N P : Mat3) :
    cutTracePair (M+N) P = cutTracePair M P + cutTracePair N P := by
  simp [cutTracePair,add_mul,Matrix.trace_add,Complex.add_re]
  ring

theorem cutTracePair_add_right (M N P : Mat3) :
    cutTracePair M (N+P) = cutTracePair M N + cutTracePair M P := by
  rw [cutTracePair_comm M,cutTracePair_add_left,cutTracePair_comm N,cutTracePair_comm P]

theorem cutTracePair_sub_left (M N P : Mat3) :
    cutTracePair (M-N) P = cutTracePair M P - cutTracePair N P := by
  simp [cutTracePair,sub_mul,Matrix.trace_sub,Complex.sub_re]
  ring

theorem cutTracePair_sub_right (M N P : Mat3) :
    cutTracePair M (N-P) = cutTracePair M N - cutTracePair M P := by
  rw [cutTracePair_comm M,cutTracePair_sub_left,cutTracePair_comm N,cutTracePair_comm P]

theorem cutTracePair_smul_left (r : ℝ) (M N : Mat3) :
    cutTracePair (r • M) N = r * cutTracePair M N := by
  unfold cutTracePair
  rw [smul_mul_assoc,Matrix.trace_smul,Complex.smul_re]
  change -(r * (M*N).trace.re) = r * -(M*N).trace.re
  ring

theorem cutTracePair_smul_right (r : ℝ) (M N : Mat3) :
    cutTracePair M (r • N) = r * cutTracePair M N := by
  rw [cutTracePair_comm M,cutTracePair_smul_left,cutTracePair_comm N]

theorem cutTracePair_vectorAd (G : SmoothSU3 E) (x : E) (M N : Mat3) :
    cutTracePair (vectorAd G x M) (vectorAd G x N) = cutTracePair M N := by
  unfold cutTracePair
  rw [← vectorAd_mul, vectorAd_trace]

noncomputable def gaugeCutGram (U : SmoothSU3 E) (A : ChartConnection E)
    (x a b : E) : Sym2 ℝ :=
  let jt := covariantCurrent A U x a
  let js := covariantCurrent A U x b
  ⟨cutTracePair jt jt,cutTracePair jt js,cutTracePair js js⟩

theorem gaugeCutGram_invariant (G U : SmoothSU3 E) (A : ChartConnection E) (x a b : E) :
    gaugeCutGram (vectorGauge G U) (gaugeConnection G A) x a b =
      gaugeCutGram U A x a b := by
  simp only [gaugeCutGram,vectorGauge_current,cutTracePair_vectorAd]

theorem loadedGaugeCut_invariant (G U : SmoothSU3 E) (A : ChartConnection E)
    (q : Sym2 ℝ) (κ : ℝ) (x a b : E) :
    (SheetMetric.mk q (gaugeCutGram (vectorGauge G U) (gaugeConnection G A) x a b) κ).loaded =
      (SheetMetric.mk q (gaugeCutGram U A x a b) κ).loaded := by
  rw [gaugeCutGram_invariant]

/-- Set each coefficient to −T κ √(−γ) γ^{ab} for the compact
Polyakov term of the manuscript, holding the auxiliary metric fixed. -/
noncomputable def compactKineticDensity (c : Sym2 ℝ) (jt js : Mat3) : ℝ :=
  (c.tt * cutTracePair jt jt + 2*c.ts * cutTracePair jt js +
    c.ss * cutTracePair js js) / 2

noncomputable def compactKineticMomentum (c : Sym2 ℝ) (jt js : Mat3) : Mat3 :=
  c.tt • jt + c.ts • js

theorem compactKineticMomentum_vectorAd (G : SmoothSU3 E) (x : E) (c : Sym2 ℝ) (jt js : Mat3) :
    compactKineticMomentum c (vectorAd G x jt) (vectorAd G x js) =
      vectorAd G x (compactKineticMomentum c jt js) := by
  unfold compactKineticMomentum
  rw [vectorAd_add,vectorAd_smul,vectorAd_smul]

theorem kineticDensity_time_expand (c : Sym2 ℝ) (jt js H : Mat3) (t : ℝ) :
    compactKineticDensity c (jt+t • H) js =
      compactKineticDensity c jt js +
        cutTracePair (compactKineticMomentum c jt js) H * t +
        (c.tt * cutTracePair H H / 2) * (t*t) := by
  unfold compactKineticDensity compactKineticMomentum
  simp only [cutTracePair_add_left,cutTracePair_add_right,cutTracePair_smul_left,cutTracePair_smul_right]
  rw [cutTracePair_comm H jt,cutTracePair_comm H js]
  ring

theorem compactKineticMomentum_firstVariation (c : Sym2 ℝ) (jt js H : Mat3) :
    HasDerivAt (fun t : ℝ => compactKineticDensity c (jt+t • H) js)
      (cutTracePair (compactKineticMomentum c jt js) H) 0 := by
  let f := compactKineticDensity c jt js
  let p := cutTracePair (compactKineticMomentum c jt js) H
  let q := c.tt * cutTracePair H H / 2
  have he := funext (kineticDensity_time_expand c jt js H)
  change (fun t : ℝ => compactKineticDensity c (jt+t • H) js) =
    (fun t : ℝ => f + p*t + q*(t*t)) at he
  rw [he]
  have d0 : HasDerivAt (fun _ : ℝ => f) 0 0 := hasDerivAt_const 0 f
  have d1 : HasDerivAt (fun t : ℝ => p*t) (p*1) 0 :=
    (hasDerivAt_id (0:ℝ)).const_mul p
  have d2 : HasDerivAt (fun t : ℝ => q*(t*t)) (q*(1*0+0*1)) 0 :=
    ((hasDerivAt_id (0:ℝ)).mul (hasDerivAt_id (0:ℝ))).const_mul q
  have d : HasDerivAt (fun t : ℝ => f+p*t+q*(t*t)) (0+p*1+q*(1*0+0*1)) 0 :=
    (d0.add d1).add d2
  convert d using 1 <;> simp [p]

noncomputable def connectionVariation (U : SmoothSU3 E) (x : E) (H : Mat3) : Mat3 :=
  invField U x * H * U.field x - H

theorem connectionVariation_pair (U : SmoothSU3 E) (x : E) (P H : Mat3) :
    cutTracePair P (connectionVariation U x H) = cutTracePair (vectorAd U x P - P) H := by
  unfold connectionVariation
  rw [cutTracePair_sub_right,cutTracePair_sub_left]
  unfold cutTracePair vectorAd
  simp only [← mul_assoc]
  rw [Matrix.trace_mul_comm (P * invField U x * H) (U.field x)]
  simp only [← mul_assoc]

noncomputable def compactKineticConnectionSource (U : SmoothSU3 E) (x : E)
    (c : Sym2 ℝ) (jt js : Mat3) : Mat3 :=
  let P := compactKineticMomentum c jt js
  vectorAd U x P - P

/-- Variation of just the time connection component, with the
spatial component and auxiliary metric fixed. The computed source
is only the kinetic contribution to the gauge equation. -/
theorem compactKineticConnection_firstVariation (U : SmoothSU3 E) (x : E)
    (c : Sym2 ℝ) (jt js H : Mat3) :
    HasDerivAt (fun t : ℝ => compactKineticDensity c (jt+t • connectionVariation U x H) js)
      (cutTracePair (compactKineticConnectionSource U x c jt js) H) 0 := by
  unfold compactKineticConnectionSource
  rw [← connectionVariation_pair]
  exact compactKineticMomentum_firstVariation c jt js (connectionVariation U x H)

theorem covariantCurrent_connection_expand (A : ChartConnection E) (U : SmoothSU3 E) (x a : E)
    (t : ℝ) (H : Mat3) :
    covariantCurrent (fun y b => A y b + t • H) U x a =
      covariantCurrent A U x a + t • connectionVariation U x H := by
  simp only [covariantCurrent_split,connectionVariation,mul_add,add_mul,smul_sub,
    mul_smul_comm,smul_mul_assoc]
  abel

end SAQG.Foundation.WessZumino
