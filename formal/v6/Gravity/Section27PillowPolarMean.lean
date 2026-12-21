import Gravity.Section27PillowRadialLift
import Gravity.Section27QuietArea
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! Literal polar integration on the physical pillow lift and the source's
Cartesian metric-area cap. Reconstructed after workspace loss. -/
namespace SAQG.Full.Gravity.ProductScreen
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000

theorem actual_pillow_polar_corner_norm_sq (r θ : ℝ) :
    cornerNormSq (polarCoord.symm (r, θ))=r^2 := by
  change (r*Real.cos θ)^2+(r*Real.sin θ)^2=r^2
  calc
    _ = r^2*(Real.sin θ^2+Real.cos θ^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]

theorem actual_pillow_ordinary_disk_polar_integral (G : ℝ×ℝ→ℝ) (f : ℝ→ℝ)
    (R : ℝ) (R0 : 0≤R)
    (E : ∀ r θ : ℝ, 0<r → r*G (polarCoord.symm (r,θ))=f r) :
    (∫ z in {z : ℝ×ℝ | cornerNormSq z≤R^2}, G z) =
      2*Real.pi*(∫ r in (0:ℝ)..R,f r) := by
  let D : Set (ℝ×ℝ) := {z | cornerNormSq z≤R^2}
  have Dm : MeasurableSet D := (isClosed_le (by unfold cornerNormSq; fun_prop) continuous_const).measurableSet
  let J : ℝ×ℝ→ℝ := fun q=>(Ioc (0:ℝ) R).indicator f q.1
  have E' : EqOn (fun q : ℝ×ℝ=>q.1 • D.indicator G (polarCoord.symm q)) J polarCoord.target := by
    rintro ⟨r,θ⟩ h
    have r0 : 0<r := h.1
    have hd : polarCoord.symm (r,θ) ∈ D ↔ r≤R := by
      change cornerNormSq (polarCoord.symm (r,θ))≤R^2 ↔ _
      rw [actual_pillow_polar_corner_norm_sq]
      exact sq_le_sq₀ r0.le R0
    change r • D.indicator G (polarCoord.symm (r,θ))=(Ioc (0:ℝ) R).indicator f r
    by_cases hR : r≤R
    · rw [indicator_of_mem (hd.mpr hR)]
      change r*G (polarCoord.symm (r,θ))=(Ioc (0:ℝ) R).indicator f r
      rw [indicator_of_mem (show r∈Ioc (0:ℝ) R from ⟨r0,hR⟩),E r θ r0]
    · rw [indicator_of_notMem (fun H=>hR (hd.mp H)),smul_zero]
      exact (indicator_of_notMem (fun H : r∈Ioc (0:ℝ) R=>hR H.2) f).symm
  change (∫ z in D,G z)=_
  rw [← integral_indicator Dm,← integral_comp_polarCoord_symm, setIntegral_congr_fun
    polarCoord.open_target.measurableSet E']
  change (∫ q in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,J q) = _
  have P := setIntegral_prod_mul (μ:=volume) (ν:=volume) ((Ioc (0:ℝ) R).indicator f)
    (fun _ : ℝ=>1) (Ioi 0) (Ioo (-Real.pi) Real.pi)
  have I : (Ioi (0:ℝ)).indicator ((Ioc (0:ℝ) R).indicator f) = (Ioc (0:ℝ) R).indicator f := by
    funext r
    by_cases Hr : r∈Ioi (0:ℝ)
    · rw [indicator_of_mem Hr]
    · rw [indicator_of_notMem Hr,indicator_of_notMem (fun H : r∈Ioc (0:ℝ) R=>Hr H.1)]
  rw [Measure.volume_eq_prod]
  simpa only [J,mul_one] using (show
    (∫ q in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, (Ioc (0:ℝ) R).indicator f q.1 * 1 ∂(volume : Measure ℝ).prod volume) =
      2*Real.pi*(∫ r in (0:ℝ)..R,f r) from by
      rw [P,← integral_indicator measurableSet_Ioi,I,
        integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le R0,
        integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      simp only [smul_eq_mul,mul_one]
      ring)

theorem actual_pillow_ordinary_disk_integral_squared (f : ℝ→ℝ) (F : Continuous f)
    (R : ℝ) (R0 : 0≤R) :
    (∫ z in {z : ℝ×ℝ | cornerNormSq z≤R^2}, f (cornerNormSq z)) =
      Real.pi*(∫ s in (0:ℝ)..R^2,f s) := by
  rw [actual_pillow_ordinary_disk_polar_integral _ (fun r=>r*f (r^2)) R R0]
  · have E := intervalIntegral.integral_comp_mul_deriv
      (f:=fun r : ℝ=>r^2) (f':=fun r=>2*r) (g:=f) (a:=0) (b:=R)
      (fun r _=>by simpa only [Nat.cast_ofNat,show (2:ℕ)-1=1 from rfl,pow_one] using hasDerivAt_pow 2 r)
      (continuous_const.mul continuous_id).continuousOn F
    rw [zero_pow (by decide : (2:ℕ)≠0)] at E
    have A : (∫ x in (0:ℝ)..R,f (x^2)*(2*x)) = 2*(∫ x in (0:ℝ)..R,x*f (x^2)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr fun x _=>by ring
    change (∫ x in (0:ℝ)..R,f (x^2)*(2*x))=_ at E
    rw [A] at E
    rw [← E]
    ring
  · intro r θ _
    rw [actual_pillow_polar_corner_norm_sq]

theorem actual_quiet_cartesian_cap_radial_integral (f : ℝ→ℝ) :
    (∫ z, f (cornerRad z) ∂capAreaCartesian) =
      2*Real.pi*(∫ r in (0:ℝ)..4,capRadiusProfile r*f r) := by
  unfold capAreaCartesian
  rw [integral_withDensity_eq_integral_toReal_smul
    (actual_cartesian_cap_area_weight_continuous.measurable.ennreal_ofReal)
    (ae_of_all _ (fun z=>ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal
    ((show (0:ℝ)≤1/2 by norm_num).trans (actual_cartesian_cap_area_weight_bounds _).1),smul_eq_mul]
  change (∫ z in {z : ℝ×ℝ | cornerNormSq z≤(4:ℝ)^2}, concreteCapAreaWeight z*f (cornerRad z))=_
  apply actual_pillow_ordinary_disk_polar_integral _ _ 4 (by norm_num)
  intro r θ r0
  let z := polarCoord.symm (r,θ)
  have q : cornerNormSq z=r^2 := actual_pillow_polar_corner_norm_sq r θ
  have q0 : 0<cornerNormSq z := q.symm ▸ pow_pos r0 2
  have R : cornerRad z=r := (congrArg Real.sqrt q).trans (Real.sqrt_sq r0.le)
  change r * (concreteCapAreaWeight z*f (cornerRad z))=_
  rw [concreteCapAreaWeight,actual_cartesian_cap_det_away z q0,R]
  change r*(Real.sqrt ((capRadiusProfile r/r)^2)*f r)=_
  rw [Real.sqrt_sq (div_nonneg (capRadiusProfile_pos r r0).le r0.le)]
  field_simp [r0.ne']

#print axioms actual_pillow_polar_corner_norm_sq
#print axioms actual_pillow_ordinary_disk_polar_integral
#print axioms actual_pillow_ordinary_disk_integral_squared
#print axioms actual_quiet_cartesian_cap_radial_integral
end
end SAQG.Full.Gravity.ProductScreen
