import Gravity.Section27WeldJacobians
import Gravity.Section27GaugeUniqueness

/-! The same genuine smooth conformal metric in the old annulus is
obtained by pullback via the actual cap weld and via either signed
flat square. Unlike equality of determinants alone this compares the
entire bilinear metric and therefore its inverse covector frame. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
namespace SAQG.Full.Gravity.ProductScreen

def actualOldWeldMetric (Z v w : ℝ×ℝ) : ℝ :=
    oldWeldChartWeight Z * flatDot v w

theorem actual_old_weld_metric_flat_pullback (s : Bool) (z v w : ℝ×ℝ)
    (hz : 0<cornerNormSq z) :
    actualOldWeldMetric (rawCornerSquare s z)
      (rawCornerSquareDerivative s z v) (rawCornerSquareDerivative s z w)=flatDot v w := by
  have he : flatDot (rawCornerSquareDerivative s z v) (rawCornerSquareDerivative s z w)
      = 4*cornerNormSq z*flatDot v w := by
    unfold rawCornerSquareDerivative
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    cases s <;> simp [sheetSign,flatDot,cornerNormSq] <;> ring
  rw [actualOldWeldMetric,oldWeldChartWeight,cornerRad,actual_raw_corner_normSq,
    Real.sqrt_sq hz.le,he]
  field_simp [hz.ne']

theorem actual_cap_collar_derivative_radial_expression (z v : ℝ×ℝ) :
    capCollarDerivative z v =
      cornerScale (concreteCollarFactor (cornerRad z)) v +
      cornerScale (concreteCollarFactorSlope (cornerRad z)*radialForm z v) z := by
  unfold capCollarDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext <;> simp [cornerScale,radialForm,div_eq_mul_inv] <;> ring

private theorem radial_form_under_positive_radial_rescale
    (z v : ℝ×ℝ) (a da : ℝ) (ha : 0<a) (hr : 0<cornerRad z) :
    radialForm (cornerScale a z) (cornerScale a v+cornerScale da z) =
      a*radialForm z v+da*cornerRad z := by
  have hr2 : (cornerRad z)^2=z.1^2+z.2^2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  unfold radialForm
  rw [corner_scale_rad _ ha.le]
  simp only [cornerScale,Prod.fst_add,Prod.snd_add]
  field_simp [ha.ne',hr.ne']
  rw [hr2]
  ring

theorem actual_old_weld_metric_cap_pullback (z v w : ℝ×ℝ)
    (hz : 3<cornerRad z) :
    actualOldWeldMetric (actual_cap_disk_weld z)
      (capCollarDerivative z v) (capCollarDerivative z w)=concreteCapMetric z v w := by
  let r := cornerRad z
  let σ := r+concreteWeldIntercept
  let a := concreteCollarFactor r
  let b := concreteCollarFactorSlope r
  have hr : 0<r := (by norm_num : (0:ℝ)<3).trans hz
  have hσ : 0<σ := by unfold σ; linarith only [hr,concreteWeldIntercept_bounds.1]
  have ha : 0<a := div_pos (sq_pos_of_pos hσ) hr
  have hq : 0<cornerNormSq z := Real.sqrt_pos.mp hr
  have hW : actual_cap_disk_weld z=cornerScale a z := by
    unfold actual_cap_disk_weld capWeldFactor a concreteCollarFactor r
    rw [if_neg hr.ne',concreteWeldRadius_collar _ (by linarith only [hz])]
  have hR : cornerRad (actual_cap_disk_weld z)=σ^2 := by
    rw [actual_cap_disk_weld_radius,concreteWeldRadius_collar _ (by linarith only [hz])]
  have hS : coreRadius actualSmoothUnitCore.w (1/2) r=σ/2 := by
    rw [concreteWeldRadius_metric_collar _ hz.le,concreteWeldRadius_collar _ (by linarith only [hz])]
  have hA : a+b*r=2*σ := by
    unfold a b σ concreteCollarFactor concreteCollarFactorSlope
    field_simp [hr.ne'] <;> ring
  have hRad (p : ℝ×ℝ) :
      radialForm (actual_cap_disk_weld z) (capCollarDerivative z p)=2*σ*radialForm z p := by
    rw [hW,actual_cap_collar_derivative_radial_expression]
    change radialForm (cornerScale a z) (cornerScale a p+cornerScale (b*radialForm z p) z)=_
    rw [radial_form_under_positive_radial_rescale z p a _ ha hr,←hA]
    ring
  have hAng (p : ℝ×ℝ) :
      angularForm (actual_cap_disk_weld z) (capCollarDerivative z p)=angularForm z p := by
    rw [hW,actual_cap_collar_derivative_radial_expression]
    exact actual_weld_radial_rescale_preserves_angle z p a (b*radialForm z p) ha.ne' hq.ne'
  have hZ : 0<cornerNormSq (actual_cap_disk_weld z) :=
    Real.sqrt_pos.mp (by rw [←show cornerRad (actual_cap_disk_weld z)=
      Real.sqrt (cornerNormSq (actual_cap_disk_weld z)) from rfl,hR]; exact sq_pos_of_pos hσ)
  have he := actual_cartesian_polar_metric_identity (actual_cap_disk_weld z)
    (capCollarDerivative z v) (capCollarDerivative z w) hZ
  rw [hR,hRad,hRad,hAng,hAng] at he
  rw [actualOldWeldMetric,oldWeldChartWeight,hR,←he,concreteCapMetric,if_neg hq.ne']
  change 1/(4*σ^2)*((2*σ*radialForm z v)*(2*σ*radialForm z w)+
    (σ^2)^2*(angularForm z v*angularForm z w)) =
      radialForm z v*radialForm z w+
        (coreRadius actualSmoothUnitCore.w (1/2) r)^2*(angularForm z v*angularForm z w)
  rw [hS]
  field_simp [hσ.ne'] <;> ring

theorem actual_old_weld_inverse_quadratic (Z v : ℝ×ℝ) (hZ : 0<cornerRad Z) :
    dirichletQuad (4*cornerRad Z) 0 (4*cornerRad Z) v.1 v.2 =
      (oldWeldChartWeight Z)⁻¹ * flatDot v v := by
  unfold dirichletQuad oldWeldChartWeight flatDot
  field_simp [hZ.ne'] <;> ring

#print axioms actual_old_weld_metric_flat_pullback
#print axioms actual_cap_collar_derivative_radial_expression
#print axioms actual_old_weld_metric_cap_pullback
#print axioms actual_old_weld_inverse_quadratic
end SAQG.Full.Gravity.ProductScreen
