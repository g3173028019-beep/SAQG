import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Weighted 1D variance inequality used by the source S₂ argument.
Solve the stated inhomogeneous first-order equation on finite intervals
with zero weighted boundary values. Exhaustion proves the infinite-line
inequality without presuming decay of the solution on the infinite line. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace SAQG.Full.Dynamics.RingS2
set_option maxHeartbeats 900000

private theorem interval_exp_pos (V : ℝ → ℝ) (hV : Continuous V) {a b : ℝ} (hab : a < b) :
    0 < ∫ y in a..b, Real.exp (-V y) := by
  have hc : Continuous (fun y => Real.exp (-V y)) := hV.neg.rexp
  apply (intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun y => (Real.exp_pos (-V y)).le) (hc.intervalIntegrable a b)).2
  have hU : Function.support (fun y => Real.exp (-V y)) = univ := by
    ext y
    simp [(Real.exp_pos (-V y)).ne']
  simpa [hU,Real.volume_Ioc] using hab

private theorem weighted_variance_interval (V V1 V2 f f1 : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hV : ∀ y, HasDerivAt V (V1 y) y) (hV1 : ∀ y, HasDerivAt V1 (V2 y) y)
    (hV2 : Continuous V2) (hg : ∀ y, HasDerivAt f (f1 y) y)
    (hgc : Continuous f1) (hpos : ∀ y, 0 < V2 y) :
    let ρ := fun y => Real.exp (-V y)
    (∫ y in a..b, f y^2 * ρ y) -
        (∫ y in a..b, f y * ρ y)^2/(∫ y in a..b, ρ y) ≤
      ∫ y in a..b, (f1 y^2/V2 y)*ρ y := by
  intro ρ
  let Z := ∫ y in a..b, ρ y
  let E := ∫ y in a..b, f y * ρ y
  let c := E/Z
  let g := fun y => f y-c
  let F := fun y => ∫ t in a..y, g t*ρ t
  let w := fun y => F y / ρ y
  let wp := fun y => g y + V1 y*w y
  have hcont : Continuous V := continuous_iff_continuousAt.2 (fun y => (hV y).continuousAt)
  have hcont1 : Continuous V1 := continuous_iff_continuousAt.2 (fun y => (hV1 y).continuousAt)
  have hfc : Continuous f := continuous_iff_continuousAt.2 (fun y => (hg y).continuousAt)
  have hgc' : Continuous g := hfc.sub continuous_const
  have hrho (y : ℝ) : HasDerivAt ρ (-V1 y * ρ y) y := by
    simpa only [ρ,Pi.neg_apply,mul_comm] using (hV y).neg.exp
  have hrc : Continuous ρ := hcont.neg.rexp
  have hrp (y : ℝ) : 0 < ρ y := Real.exp_pos _
  have hZ : 0 < Z := interval_exp_pos V hcont hab
  have hcZ : c*Z=E := div_mul_cancel₀ _ hZ.ne'
  have hFc := hgc'.mul hrc
  have hF (y : ℝ) : HasDerivAt F (g y*ρ y) y :=
    intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable _ _)
      hFc.aestronglyMeasurable.stronglyMeasurableAtFilter hFc.continuousAt
  have hFa : F a = 0 := by simp [F]
  have hFb : F b = 0 := by
    have he : (fun t => g t*ρ t) = (fun t => f t*ρ t-c*ρ t) := by
      funext t; unfold g; ring
    unfold F
    rw [he]
    have hsub := intervalIntegral.integral_sub
      (μ:=volume) ((hfc.mul hrc).intervalIntegrable a b)
      ((hrc.const_mul c).intervalIntegrable a b)
    change (∫ t in a..b, f t*ρ t-c*ρ t) = E - (∫ t in a..b, c*ρ t) at hsub
    rw [hsub,intervalIntegral.integral_const_mul]
    change E-c*Z=0
    linarith
  have hwa : w a = 0 := by simp [w,hFa]
  have hwb : w b = 0 := by simp [w,hFb]
  have hw (y : ℝ) : HasDerivAt w (wp y) y := by
    convert (hF y).div (hrho y) (hrp y).ne' using 1
    dsimp only [wp,w]
    field_simp [(hrp y).ne']
    ring
  have hWc : Continuous w := continuous_iff_continuousAt.2 (fun y => (hw y).continuousAt)
  have hPc : Continuous wp := hgc'.add (hcont1.mul hWc)
  have const_eq (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q) :
      (∫ y in a..b, p y+q y) = (∫ y in a..b, p y)+(∫ y in a..b, q y) :=
    intervalIntegral.integral_add (hp.intervalIntegrable _ _) (hq.intervalIntegrable _ _)
  let var := ∫ y in a..b, (g y)^2*ρ y
  have hVar : var = (∫ y in a..b, f y^2*ρ y)-E^2/Z := by
    have he : (fun y => (g y)^2*ρ y) =
        (fun y => f y^2*ρ y + (-2*c)*(f y*ρ y) + c^2*ρ y) := by
      funext y; unfold g; ring
    dsimp only [var]
    rw [he,const_eq (fun y => f y^2*ρ y + (-2*c)*(f y*ρ y)) (fun y => c^2*ρ y)
      (((hfc.pow 2).mul hrc).add ((hfc.mul hrc).const_mul _)) (hrc.const_mul _),
      const_eq (fun y => f y^2*ρ y) (fun y => (-2*c)*(f y*ρ y))
        ((hfc.pow 2).mul hrc) ((hfc.mul hrc).const_mul _)]
    simp_rw [intervalIntegral.integral_const_mul]
    change _ + (-2*c)*E + c^2*Z = _-E^2/Z
    dsimp only [c]
    field_simp [hZ.ne']
    ring
  have hv : var = -(∫ y in a..b, w y*f1 y*ρ y) := by
    have hh (y : ℝ) : F y = w y*ρ y := by
      unfold w
      exact (div_mul_cancel₀ _ (hrp y).ne').symm
    have he (y : ℝ) : HasDerivAt (fun t => g t*F t)
        (w y*f1 y*ρ y+g y^2*ρ y) y := by
      convert ((hg y).sub_const c).mul (hF y) using 1
      rw [hh y]
      ring
    have hc' := ((hWc.mul hgc).mul hrc).add ((hgc'.pow 2).mul hrc)
    have hs := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => he y) (hc'.intervalIntegrable a b)
    rw [const_eq (fun y => w y*f1 y*ρ y) (fun y => g y^2*ρ y)
      ((hWc.mul hgc).mul hrc) ((hgc'.pow 2).mul hrc),hFa,hFb] at hs
    change _ + var = _ at hs
    simp only [mul_zero,sub_zero] at hs
    linarith
  have he' (y : ℝ) : HasDerivAt (fun t => V1 t*w t^2*ρ t)
      ((wp y^2+V2 y*w y^2)*ρ y-g y^2*ρ y) y := by
    convert (((hV1 y).mul ((hw y).pow 2)).mul (hrho y)) using 1
    simp only [wp,Pi.mul_apply,Pi.pow_apply]
    ring
  have hs' := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => he' y) (((((hPc.pow 2).add (hV2.mul (hWc.pow 2))).mul hrc).sub
      ((hgc'.pow 2).mul hrc)).intervalIntegrable (μ:=volume) a b)
  have hsub := intervalIntegral.integral_sub (μ:=volume)
    (((hPc.pow 2).add (hV2.mul (hWc.pow 2))).mul hrc |>.intervalIntegrable a b)
    (((hgc'.pow 2).mul hrc).intervalIntegrable a b)
  change (∫ y in a..b, (wp y^2+V2 y*w y^2)*ρ y-g y^2*ρ y) =
      (∫ y in a..b, (wp y^2+V2 y*w y^2)*ρ y) - (∫ y in a..b, g y^2*ρ y) at hsub
  rw [hsub,hwa,hwb] at hs'
  have hEq : (∫ y in a..b, (wp y^2+V2 y*w y^2)*ρ y) = var := by
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,sub_zero] at hs'
    exact sub_eq_zero.mp hs'
  have hm (y : ℝ) : (wp y^2+V2 y*w y^2)*ρ y ≥ V2 y*w y^2*ρ y := by
    nlinarith [mul_nonneg (sq_nonneg (wp y)) (hrp y).le]
  have hA := intervalIntegral.integral_mono_on (μ:=volume)
    (f:=fun y => V2 y*w y^2*ρ y) (g:=fun y => (wp y^2+V2 y*w y^2)*ρ y)
    hab.le ((hV2.mul (hWc.pow 2) |>.mul hrc).intervalIntegrable a b)
    (((hPc.pow 2).add (hV2.mul (hWc.pow 2)) |>.mul hrc).intervalIntegrable a b)
    (fun y _ => hm y)
  rw [hEq] at hA
  have hc'' := ((hgc.pow 2).div hV2 (fun y => (hpos y).ne')).mul hrc
  have hM (y : ℝ) : -(2*(w y*f1 y*ρ y)) ≤ V2 y*w y^2*ρ y + (f1 y^2/V2 y)*ρ y := by
    have hy := div_nonneg (sq_nonneg (V2 y*w y+f1 y)) (hpos y).le
    have he : (V2 y*w y+f1 y)^2/V2 y = V2 y*w y^2+2*w y*f1 y+f1 y^2/V2 y := by field_simp [(hpos y).ne']; ring
    rw [he] at hy
    have hz := mul_nonneg hy (hrp y).le
    linarith
  have hB := intervalIntegral.integral_mono_on (μ:=volume)
    (f:=fun y => (-2)*(w y*f1 y*ρ y))
    (g:=fun y => V2 y*w y^2*ρ y+(f1 y^2/V2 y)*ρ y) hab.le
    (((hWc.mul hgc).mul hrc).const_mul (-2) |>.intervalIntegrable a b)
    (((hV2.mul (hWc.pow 2) |>.mul hrc).add hc'').intervalIntegrable a b)
    (fun y _ => by simpa only [neg_mul,one_mul] using hM y)
  rw [intervalIntegral.integral_const_mul,const_eq (fun y => V2 y*w y^2*ρ y)
    (fun y => (f1 y^2/V2 y)*ρ y) ((hV2.mul (hWc.pow 2)).mul hrc) hc''] at hB
  rw [← hVar]
  linarith

theorem weighted_variance_real (V V1 V2 f f1 : ℝ → ℝ)
    (hV : ∀ y, HasDerivAt V (V1 y) y) (hV1 : ∀ y, HasDerivAt V1 (V2 y) y)
    (hV2 : Continuous V2) (hg : ∀ y, HasDerivAt f (f1 y) y)
    (hgc : Continuous f1) (hpos : ∀ y, 0 < V2 y)
    (hZ : Integrable (fun y => Real.exp (-V y))) (hZp : 0 < ∫ y, Real.exp (-V y))
    (hE : Integrable (fun y => f y * Real.exp (-V y)))
    (hQ : Integrable (fun y => f y^2 * Real.exp (-V y)))
    (hR : Integrable (fun y => (f1 y^2/V2 y)* Real.exp (-V y))) :
    (∫ y, f y^2 * Real.exp (-V y)) - (∫ y, f y * Real.exp (-V y))^2/(∫ y, Real.exp (-V y)) ≤
      ∫ y, (f1 y^2/V2 y) * Real.exp (-V y) := by
  have ht := (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have hb : Tendsto (fun r : ℝ => -r) atTop atBot := tendsto_neg_atTop_atBot
  have lZ := intervalIntegral_tendsto_integral hZ hb ht
  have lE := intervalIntegral_tendsto_integral hE hb ht
  have lQ := intervalIntegral_tendsto_integral hQ hb ht
  have lR := intervalIntegral_tendsto_integral hR hb ht
  apply le_of_tendsto_of_tendsto (lQ.sub ((lE.pow 2).div lZ hZp.ne')) lR
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact weighted_variance_interval V V1 V2 f f1 (-r) r (by linarith)
    hV hV1 hV2 hg hgc hpos

#print axioms weighted_variance_real
end SAQG.Full.Dynamics.RingS2
