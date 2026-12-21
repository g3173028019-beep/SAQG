import Release.Section32PhysicalPVCoreHolder
import Release.Section33SignedRealJoint

/-! A uniform half-Hölder modulus for the genuine PV boundary follows
from the actual finite mass and short-scale Lipschitz density. It does
not rely on differentiation of an undifferentiated asymptotic formula. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Set Filter MeasureTheory
open scoped Topology
namespace SAQG.Release.Section33
open SAQG.Release.Section32 SAQG.Release.PrincipalValue

private theorem inv_sqrt_product_bound {A L u d : ℝ}
    (Au : |A|≤L*|u|) (Ad : |A|≤L*d) (hL : 0≤L) (hD : 0≤d) :
    |A/u|≤L*Real.sqrt d*(Real.sqrt |u|)⁻¹ := by
  by_cases u0 : u=0
  · simp [u0]
  have U : 0 < |u| := abs_pos.mpr u0
  have R : 0<Real.sqrt |u| := Real.sqrt_pos.2 U
  have V : |A|≤ L*Real.sqrt d*Real.sqrt |u| := by
    have sq := mul_le_mul Au Ad (abs_nonneg A) (mul_nonneg hL (abs_nonneg u))
    have E : (L*Real.sqrt d*Real.sqrt |u|)^2 = (L*|u|)*(L*d) := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hD,Real.sq_sqrt U.le]
      ring
    have H : |A|^2≤(L*Real.sqrt d*Real.sqrt |u|)^2 := by simpa only [pow_two, E] using sq
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp H
  rw [abs_div]
  calc
    _ ≤ (L*Real.sqrt d*Real.sqrt |u|)/|u| := div_le_div_of_nonneg_right V U.le
    _ = (L*Real.sqrt d*Real.sqrt |u|)/(Real.sqrt |u|)^2 :=
      congrArg (fun t=>(L*Real.sqrt d*Real.sqrt |u|)/t) (Real.sq_sqrt U.le).symm
    _ = _ := by field_simp [R.ne']

private theorem local_core_half_holder (f : ℝ→ℝ) (L r : ℝ) (hL : 0≤L)
    (hr : 0<r) (hr1 : r≤1) (hf : Measurable f) (_hi : Integrable f)
    (Lip : ∀ a b : ℝ, |b-a|<1 → |f b-f a|≤L*|b-a|)
    (s t : ℝ) (hp : |t-s|<1) :
    |translatedPVCore f r t - translatedPVCore f r s| ≤
      (2*L*(∫ u in Ioo (-r) r,(Real.sqrt |u|)⁻¹))*Real.sqrt |t-s| := by
  let J := Ioo (-r) r
  let v := fun u : ℝ=>(Real.sqrt |u|)⁻¹
  have Vi : IntegrableOn v J := reciprocal_sqrt_abs_integrable r hr
  have fin : volume J<⊤ := (measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  have A (c : ℝ) : IntegrableOn (fun u : ℝ=>(f (c+u)-f c)/u) J := by
    apply (integrableOn_const (C := L) fin.ne).mono'
      (((hf.comp (by fun_prop)).sub measurable_const).div measurable_id).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
    have near : |u|<r := abs_lt.mpr hu
    by_cases H : u=0
    · simp [H,hL]
    · change |(f (c+u)-f c)/u|≤L
      rw [abs_div]
      apply (div_le_iff₀ (abs_pos.mpr H)).mpr
      simpa only [add_sub_cancel_left] using Lip c (c+u)
        (by rw [add_sub_cancel_left]; exact near.trans_le hr1)
  have E : translatedPVCore f r t - translatedPVCore f r s =
      ∫ u in J, ((f (t+u)-f t)-(f (s+u)-f s))/u := by
    unfold translatedPVCore J
    rw [←integral_sub (A t) (A s)]
    exact integral_congr_ae (ae_of_all _ fun u=>by
      change (f (t+u)-f t)/u-(f (s+u)-f s)/u=((f (t+u)-f t)-(f (s+u)-f s))/u
      ring)
  rw [E,←Real.norm_eq_abs]
  have V' : IntegrableOn (fun u=>2*L*Real.sqrt |t-s| *v u) J := Vi.const_mul _
  have H : ‖∫ u in J,((f (t+u)-f t)-(f (s+u)-f s))/u‖≤
      ∫ u in J,2*L*Real.sqrt |t-s| *v u := by
    apply norm_integral_le_of_norm_le V'
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
    have near : |u|<1 := (abs_lt.mpr hu).trans_le hr1
    rw [Real.norm_eq_abs]
    apply inv_sqrt_product_bound _ _ (by positivity) (abs_nonneg _)
    · refine (abs_sub _ _).trans ?_
      have P (c : ℝ) : |f (c+u)-f c|≤L*|u| := by
        simpa only [add_sub_cancel_left] using Lip c (c+u) (by rwa [add_sub_cancel_left])
      linarith only [P s,P t]
    · rw [show (f (t+u)-f t)-(f (s+u)-f s)=(f (t+u)-f (s+u))-(f t-f s) by ring]
      refine (abs_sub _ _).trans ?_
      have HL := Lip (s+u) (t+u) (by rwa [add_sub_add_right_eq_sub])
      rw [add_sub_add_right_eq_sub] at HL
      linarith only [HL,Lip s t hp]
  rw [integral_const_mul] at H
  exact H.trans_eq (by change 2*L*Real.sqrt |t-s| *(∫ u in J,v u)=_; ring)

private theorem local_outer_half_holder (f : ℝ→ℝ) (L r : ℝ) (hL : 0≤L)
    (hr : 0<r) (hf : Measurable f) (hi : Integrable f)
    (Lip : ∀ a b : ℝ, |b-a|<1 → |f b-f a|≤L*|b-a|)
    (s t : ℝ) (hp : |t-s|<1) :
    |translatedPVOuter f r t - translatedPVOuter f r s| ≤
      (2*L/r+2*(∫ u : ℝ,|f u|))*Real.sqrt |t-s| := by
  by_cases E : t=s
  · simp [E]
  let d := |t-s|
  have d0 : 0<d := abs_pos.mpr (sub_ne_zero.mpr E)
  let D := (Real.sqrt d)⁻¹
  have hD : 0<D := inv_pos.mpr (Real.sqrt_pos.2 d0)
  let J := (Ioo (-r) r)ᶜ
  let J' := Icc (-D) D
  let bound := fun u : ℝ=>J'.indicator (fun _=>L*d/r) u+
    D⁻¹*(|f (t+u)|+|f (s+u)|)
  have far (u : ℝ) (hu : u∈J) : r≤|u| := le_of_not_gt fun h=>hu (abs_lt.mp h)
  have absI (c : ℝ) : Integrable (fun u : ℝ=>|f (c+u)|) := by
    simpa only [add_comm c] using hi.abs.comp_add_right c
  have fstI : Integrable (J'.indicator (fun _=>L*d/r)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const
      isCompact_Icc.measure_lt_top.ne)
  have sndI : Integrable (fun u : ℝ=>D⁻¹*(|f (t+u)|+|f (s+u)|)) :=
    ((absI t).add (absI s)).const_mul _
  have bi : Integrable bound := fstI.add sndI
  have A (c : ℝ) : IntegrableOn (fun u : ℝ=>f (c+u)/u) J := by
    refine ((absI c).div_const r).integrableOn.mono' ((hf.comp (by fun_prop)).div measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo.compl] with u hu
    rw [Real.norm_eq_abs,abs_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hr (far u hu)
  have eq : translatedPVOuter f r t - translatedPVOuter f r s =
      ∫ u in J,(f (t+u)-f (s+u))/u := by
    unfold translatedPVOuter J
    rw [←integral_sub (A t) (A s)]
    exact integral_congr_ae (ae_of_all _ (fun u=>by
      change f (t+u)/u-f (s+u)/u=(f (t+u)-f (s+u))/u
      rw [sub_div]))
  rw [eq,←Real.norm_eq_abs]
  have H : ‖∫ u in J,(f (t+u)-f (s+u))/u‖≤∫ u in J,bound u := by
    apply norm_integral_le_of_norm_le bi.integrableOn
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo.compl] with u hu
    rw [Real.norm_eq_abs,abs_div]
    by_cases uJ : u∈J'
    · unfold bound
      rw [indicator_of_mem uJ]
      refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      have P := Lip (s+u) (t+u) (by rwa [add_sub_add_right_eq_sub])
      rw [add_sub_add_right_eq_sub] at P
      exact (div_le_div_of_nonneg_right P (abs_nonneg _)).trans
        (div_le_div_of_nonneg_left (mul_nonneg hL d0.le) hr (far u hu))
    · have F : D≤|u| := le_of_not_gt fun h=>uJ ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩
      unfold bound
      rw [indicator_of_notMem uJ,zero_add,←div_eq_inv_mul]
      exact (div_le_div_of_nonneg_right (abs_sub _ _) (abs_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) hD F)
  have non : ∀ u : ℝ,0≤bound u := fun u=>by
    unfold bound
    have SS : 0≤D⁻¹*(|f (t+u)|+|f (s+u)|) := by positivity
    by_cases h : u∈J'
    · rw [indicator_of_mem h]; exact add_nonneg (div_nonneg (mul_nonneg hL d0.le) hr.le) SS
    · rw [indicator_of_notMem h,zero_add]; exact SS
  refine H.trans ((setIntegral_le_integral bi (ae_of_all _ non)).trans ?_)
  have hSplit := integral_add fstI sndI
  change (∫ u : ℝ,bound u)=(∫ u : ℝ,J'.indicator (fun _=>L*d/r) u)+
    (∫ u : ℝ,D⁻¹*(|f (t+u)|+|f (s+u)|)) at hSplit
  rw [hSplit,
    integral_indicator measurableSet_Icc,integral_const,Measure.real_def,Measure.restrict_apply_univ,
    Real.volume_Icc,integral_const_mul,integral_add (absI t) (absI s)]
  have M : D- -D=2*D := by ring
  rw [M,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_add_left_eq_self (fun u : ℝ=>|f u|) t,integral_add_left_eq_self (fun u : ℝ=>|f u|) s]
  have R0 : 0<Real.sqrt d := Real.sqrt_pos.2 d0
  have S : d*D=Real.sqrt d := by
    change d*(Real.sqrt d)⁻¹=Real.sqrt d
    rw [←div_eq_mul_inv]
    exact (div_eq_iff R0.ne').2 (by simpa only [pow_two] using (Real.sq_sqrt d0.le).symm)
  calc
    _ = (2*L/r)*(d*D)+2*(∫ u : ℝ,|f u|)*(D⁻¹) := by ring
    _ ≤ _ := by
      rw [S,show D⁻¹=Real.sqrt d by simp [D]]
      exact le_of_eq (by unfold d; ring)

theorem signed_pv_uniform_half_holder (f : ℝ→ℝ) (L r : ℝ) (hL : 0≤L)
    (hr : 0<r) (hr1 : r≤1) (hf : Measurable f) (hi : Integrable f)
    (Lip : ∀ a b : ℝ, |b-a|<1 → |f b-f a|≤L*|b-a|) :
    ∃ C≥0, ∀ s t : ℝ, |t-s|<1 →
      |principalValue f t r-principalValue f s r| ≤ C*Real.sqrt |t-s| := by
  let J := Ioo (-r) r
  let B := 2*L*(∫ u in J,(Real.sqrt |u|)⁻¹)
  let D := 2*L/r+2*(∫ u : ℝ,|f u|)
  have b0 : 0≤B := mul_nonneg (by positivity) (integral_nonneg (fun _=>by positivity))
  have d0 : 0≤D := add_nonneg (by positivity) (mul_nonneg (by norm_num) (integral_nonneg (fun _=>by positivity)))
  refine ⟨B+D,add_nonneg b0 d0,?_⟩
  intro s t H
  have fw : Integrable (fun y : ℝ=>f y/(1+|y|)) := hi.abs.mono'
    (hf.div (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun y=>by
      simp only [Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity : 0≤1+|y|)]
      exact div_le_self (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg y)))
  have I (s : ℝ) := remainder_integrable f s r L hr hL hf
    (fun y hy=>Lip s y (hy.trans_le hr1)) fw
  rw [actual_pv_translated_core_outer f t r (I t),actual_pv_translated_core_outer f s r (I s)]
  rw [show translatedPVCore f r t + translatedPVOuter f r t -
      (translatedPVCore f r s + translatedPVOuter f r s) =
      (translatedPVCore f r t-translatedPVCore f r s)+(translatedPVOuter f r t-translatedPVOuter f r s) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (local_core_half_holder f L r hL hr hr1 hf hi Lip s t H)
    (local_outer_half_holder f L r hL hr hf hi Lip s t H)).trans_eq (by unfold B D; ring))

#print axioms signed_pv_uniform_half_holder
end SAQG.Release.Section33
