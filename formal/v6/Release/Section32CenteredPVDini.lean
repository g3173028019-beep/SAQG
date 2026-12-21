import Release.Section32ActualPhaseFromRealPV
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Exact fixed-translation symmetric local PV, and its differentiability
under an integrable Dini modulus of the density derivative. The opening
cusp h sqrt(h) has the explicit C¹ / half-Hölder derivative below. The
outer contribution of the *full* weighted density is not assumed to be
differentiable as part of the local lemma. -/
namespace SAQG.Release.Section32
open Set Filter MeasureTheory
open scoped Topology ContDiff
open SAQG.Release.PrincipalValue
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

def openingCusp (h : ℝ) : ℝ := h*Real.sqrt h

theorem opening_cusp_hasDerivAt (h : ℝ) :
    HasDerivAt openingCusp ((3/2:ℝ)*Real.sqrt h) h := by
  rcases lt_trichotomy h 0 with H|H|H
  · have Z : openingCusp =ᶠ[𝓝 h] (fun _=>0) := by
      filter_upwards [Iio_mem_nhds H] with y Y
      simp [openingCusp,Real.sqrt_eq_zero_of_nonpos (show y≤0 from Y.le)]
    rw [Real.sqrt_eq_zero_of_nonpos H.le,mul_zero]
    exact (hasDerivAt_const h 0).congr_of_eventuallyEq Z
  · subst h
    rw [Real.sqrt_zero,mul_zero,hasDerivAt_iff_tendsto_slope,slope_fun_def_field]
    have T : Tendsto Real.sqrt (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt (x:=(0:ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
    apply T.congr'
    filter_upwards [self_mem_nhdsWithin (a:=0) (s:={0}ᶜ)] with y Y
    have hy : y≠0 := Y
    unfold openingCusp
    rw [zero_mul,sub_zero,sub_zero]
    field_simp [hy]
  · have D := (hasDerivAt_id h).mul (Real.hasDerivAt_sqrt H.ne')
    have S : 0<Real.sqrt h := Real.sqrt_pos.2 H
    have E : (1:ℝ)*Real.sqrt h+h*(1/(2*Real.sqrt h))=(3/2:ℝ)*Real.sqrt h := by
      field_simp [S.ne']
      nlinarith [Real.sq_sqrt H.le]
    exact E ▸ D

theorem sqrt_half_holder_bound (x y : ℝ) :
    |Real.sqrt x-Real.sqrt y|≤Real.sqrt |x-y| := by
  wlog h : y≤x generalizing x y
  · have Q := this y x (le_of_not_ge h)
    rwa [abs_sub_comm (Real.sqrt y),abs_sub_comm y] at Q
  have S := Real.sqrt_le_sqrt h
  rw [abs_of_nonneg (sub_nonneg.mpr S),abs_of_nonneg (sub_nonneg.mpr h)]
  by_cases Y : 0≤y
  · have X : 0≤x := Y.trans h
    rw [← Real.sqrt_sq (sub_nonneg.mpr S)]
    apply Real.sqrt_le_sqrt
    nlinarith [Real.sq_sqrt X,Real.sq_sqrt Y,
      mul_nonneg (Real.sqrt_nonneg y) (sub_nonneg.mpr S)]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge Y),sub_zero]
    exact Real.sqrt_le_sqrt (by linarith)

theorem opening_cusp_derivative_half_holder (x y : ℝ) :
    |deriv openingCusp x-deriv openingCusp y| ≤ (3/2:ℝ)*Real.sqrt |x-y| := by
  rw [(opening_cusp_hasDerivAt x).deriv,(opening_cusp_hasDerivAt y).deriv,← mul_sub,abs_mul]
  exact (abs_of_nonneg (show 0≤(3/2:ℝ) by norm_num)).symm ▸
    mul_le_mul_of_nonneg_left (sqrt_half_holder_bound x y) (by norm_num)

def translatedPVCore (f : ℝ→ℝ) (r s : ℝ) : ℝ :=
  ∫ u in Ioo (-r) r,(f (s+u)-f s)/u

def translatedPVOuter (f : ℝ→ℝ) (r s : ℝ) : ℝ :=
  ∫ u in (Ioo (-r) r)ᶜ,f (s+u)/u

theorem actual_pv_translated_core_outer
    (f : ℝ→ℝ) (s r : ℝ)
    (I : Integrable (remainder f s r)) :
    principalValue f s r=translatedPVCore f r s+translatedPVOuter f r s := by
  let v : ℝ→ℝ := fun u=>remainder f s r (s+u)
  have V : Integrable v := I.comp_add_left s
  have near (u : ℝ) (U : u∈Ioo (-r) r) : v u=(f (s+u)-f s)/u := by
    have W : s+u∈window s r := by
      unfold window
      change |s+u-s|<r
      rw [add_sub_cancel_left]
      exact abs_lt.2 U
    unfold v remainder constantCore
    rw [add_sub_cancel_left,indicator_of_mem W]
  have far (u : ℝ) (U : u∈(Ioo (-r) r)ᶜ) : v u=f (s+u)/u := by
    have W : s+u∉window s r := by
      unfold window
      change ¬ |s+u-s|<r
      rw [add_sub_cancel_left]
      exact fun h=>U (abs_lt.1 h)
    unfold v remainder constantCore
    rw [add_sub_cancel_left,indicator_of_notMem W,sub_zero]
  unfold principalValue translatedPVCore translatedPVOuter
  rw [← integral_add_left_eq_self (remainder f s r) s]
  change (∫ u,v u)=_
  rw [← integral_add_compl measurableSet_Ioo V,
    setIntegral_congr_fun measurableSet_Ioo near,setIntegral_congr_fun measurableSet_Ioo.compl far]

theorem actual_translated_pv_core_hasDerivAt
    (f f' bound : ℝ→ℝ) (c s r : ℝ) (F : Measurable f) (F' : Measurable f')
    (T : s∈Ioo (c-r) (c+r))
    (D : ∀ x∈Ioo (c-2*r) (c+2*r),HasDerivAt f (f' x) x)
    (I : IntegrableOn (fun u=>(f (s+u)-f s)/u) (Ioo (-r) r))
    (B : IntegrableOn bound (Ioo (-r) r))
    (Q : ∀ᵐ u ∂volume.restrict (Ioo (-r) r),∀ x∈Ioo (c-r) (c+r),
      ‖(f' (x+u)-f' x)/u‖≤bound u) :
    HasDerivAt (translatedPVCore f r) (translatedPVCore f' r s) s := by
  let μ : Measure ℝ := volume.restrict (Ioo (-r) r)
  let J := Ioo (c-r) (c+r)
  let A : ℝ→ℝ→ℝ := fun x u=>(f (x+u)-f x)/u
  let A' : ℝ→ℝ→ℝ := fun x u=>(f' (x+u)-f' x)/u
  have L : ∀ x, AEStronglyMeasurable (A x) μ := fun x=>
    (((F.comp (measurable_const.add measurable_id)).sub measurable_const).div measurable_id).aestronglyMeasurable
  have L' : AEStronglyMeasurable (A' s) μ :=
    (((F'.comp (measurable_const.add measurable_id)).sub measurable_const).div measurable_id).aestronglyMeasurable
  have P : ∀ᵐ u ∂μ,∀ x∈J, HasDerivAt (A · u) (A' x u) x := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (-r) r) measurableSet_Ioo] with u U x X
    have hU : -r<u ∧ u<r := U
    have hX : c-r<x ∧ x<c+r := X
    have rpos : 0<r := by linarith [hU.1,hU.2]
    have X' : x∈Ioo (c-2*r) (c+2*r) := ⟨by linarith [hX.1],by linarith [hX.2]⟩
    have U' : x+u∈Ioo (c-2*r) (c+2*r) := ⟨by linarith [hX.1,hU.1],by linarith [hX.2,hU.2]⟩
    simpa [A,A',Function.comp_def] using
      (((D (x+u) U').scomp x ((hasDerivAt_id x).add_const u)).sub (D x X')).div_const u
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds T)
    (.of_forall L) I L' Q B P).2

#print axioms opening_cusp_hasDerivAt
#print axioms opening_cusp_derivative_half_holder
#print axioms actual_pv_translated_core_outer
#print axioms actual_translated_pv_core_hasDerivAt
end
end SAQG.Release.Section32
