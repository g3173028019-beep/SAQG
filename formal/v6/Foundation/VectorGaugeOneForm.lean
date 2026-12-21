import Foundation.VectorGaugeCurrent
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The vector connection transformation preserves actual
su(3)-valued linear one-forms. Tracelessness of the moving-frame
term follows by differentiation of determinant one, not by an
extra postulate about currents. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def entryCLM (i j : Fin 3) : Mat3 →L[ℝ] ℂ :=
  (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap

theorem det_hasDerivAt_identity {F : ℝ → Mat3} {V : Mat3} {r : ℝ}
    (h : HasDerivAt F V r) (hI : F r = 1) :
    HasDerivAt (fun t => (F t).det) V.trace r := by
  have he (i j : Fin 3) : HasDerivAt (fun t => F t i j) (V i j) r :=
    (entryCLM i j).hasFDerivAt.comp_hasDerivAt r h
  have hp0 := ((he 0 0).mul (he 1 1)).mul (he 2 2)
  have hp1 := ((he 0 0).mul (he 1 2)).mul (he 2 1)
  have hp2 := ((he 0 1).mul (he 1 0)).mul (he 2 2)
  have hp3 := ((he 0 1).mul (he 1 2)).mul (he 2 0)
  have hp4 := ((he 0 2).mul (he 1 0)).mul (he 2 1)
  have hp5 := ((he 0 2).mul (he 1 1)).mul (he 2 0)
  have hD := (((((hp0.sub hp1).sub hp2).add hp3).add hp4).sub hp5)
  simp only [Matrix.det_fin_three,Matrix.trace_fin_three]
  convert hD using 1 <;> simp [hI,Matrix.one_apply] <;> ring

theorem current_trace_zero (U : SmoothSU3 E) (x a : E) :
    (current U x a).trace = 0 := by
  let F := fun t : ℝ => invField U x * U.field (x + t • a)
  have hline : HasDerivAt (fun t : ℝ => x + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const a).const_add x
  have hP : HasDerivAt (fun t : ℝ => U.field (x + t • a)) (dM U.field x a) 0 := by
    have hbase : x + (0:ℝ) • a = x := by simp
    have h : HasFDerivAt U.field (fderiv ℝ U.field x) (x + (0:ℝ) • a) := by
      rw [hbase]
      exact (U.smooth.differentiable (by decide) x).hasFDerivAt
    exact h.comp_hasDerivAt 0 hline
  have hF : HasDerivAt F (current U x a) 0 := hP.const_mul (invField U x)
  have hI : F 0 = 1 := by simp [F,invField_left]
  have hD := det_hasDerivAt_identity hF hI
  have he : (fun t => (F t).det) = fun _ => (1 : ℂ) := by
    funext t
    unfold F
    rw [Matrix.det_mul,field_det_one,mul_one]
    have hm := congrArg Matrix.det (invField_left U x)
    simpa only [Matrix.det_mul,field_det_one,mul_one,Matrix.det_one] using hm
  rw [he] at hD
  exact hD.unique (hasDerivAt_const 0 1)

theorem vectorAd_star (G : SmoothSU3 E) (x : E) (M : Mat3) :
    star (vectorAd G x M) = vectorAd G x (star M) := by
  unfold vectorAd invField
  simp only [star_mul,star_star,mul_assoc]

theorem vectorAd_neg (G : SmoothSU3 E) (x : E) (M : Mat3) :
    vectorAd G x (-M) = -vectorAd G x M := by
  unfold vectorAd
  noncomm_ring

theorem gaugeRightCurrent_is_ad (G : SmoothSU3 E) (x a : E) :
    gaugeRightCurrent G x a = vectorAd G x (current G x a) := by
  unfold gaugeRightCurrent vectorAd current
  rw [← mul_assoc (G.field x), invField_right G x, one_mul]

theorem gaugeRightCurrent_skew (G : SmoothSU3 E) (x a : E) :
    star (gaugeRightCurrent G x a) = -gaugeRightCurrent G x a := by
  rw [gaugeRightCurrent_is_ad,vectorAd_star,current_skewHermitian,vectorAd_neg]

theorem gaugeRightCurrent_trace_zero (G : SmoothSU3 E) (x a : E) :
    (gaugeRightCurrent G x a).trace = 0 := by
  rw [gaugeRightCurrent_is_ad,vectorAd_trace,current_trace_zero]

structure SpecialUnitaryConnection (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  atPoint : E → E →ₗ[ℝ] Mat3
  skew : ∀ x a, star (atPoint x a) = - atPoint x a
  traceless : ∀ x a, (atPoint x a).trace = 0

def SpecialUnitaryConnection.chart (A : SpecialUnitaryConnection E) : ChartConnection E :=
  fun x a => A.atPoint x a

noncomputable def vectorGaugeOneForm (G : SmoothSU3 E) (A : SpecialUnitaryConnection E) :
    SpecialUnitaryConnection E where
  atPoint x := {
    toFun := gaugeConnection G A.chart x
    map_add' a b := by
      unfold gaugeConnection gaugeRightCurrent dM SpecialUnitaryConnection.chart
      rw [map_add,map_add,vectorAd_add,add_mul]
      abel
    map_smul' r a := by
      unfold gaugeConnection gaugeRightCurrent dM SpecialUnitaryConnection.chart
      change vectorAd G x (A.atPoint x (r • a)) - fderiv ℝ G.field x (r • a) * invField G x =
        r • (vectorAd G x (A.atPoint x a) - fderiv ℝ G.field x a * invField G x)
      rw [map_smul,map_smul,vectorAd_smul,smul_mul_assoc,smul_sub] }
  skew x a := by
    change star (vectorAd G x (A.atPoint x a) - gaugeRightCurrent G x a) = _
    rw [star_sub,vectorAd_star,A.skew,vectorAd_neg,gaugeRightCurrent_skew]
    change (-vectorAd G x (A.atPoint x a)) - (-gaugeRightCurrent G x a) =
      -(vectorAd G x (A.atPoint x a) - gaugeRightCurrent G x a)
    abel
  traceless x a := by
    change (vectorAd G x (A.atPoint x a) - gaugeRightCurrent G x a).trace = 0
    rw [Matrix.trace_sub,vectorAd_trace,A.traceless,gaugeRightCurrent_trace_zero,sub_zero]

theorem vectorGaugeOneForm_current (G U : SmoothSU3 E) (A : SpecialUnitaryConnection E) (x a : E) :
    covariantCurrent (vectorGaugeOneForm G A).chart (vectorGauge G U) x a =
      vectorAd G x (covariantCurrent A.chart U x a) :=
  vectorGauge_current G U A.chart x a

end SAQG.Foundation.WessZumino
