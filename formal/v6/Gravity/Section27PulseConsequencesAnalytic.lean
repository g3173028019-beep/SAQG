import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quantitative consequences of the actual §27 fixed-time closed-screen
equations (long manuscript 7546–7563). This analytic leaf does not
assert elliptic existence or choose a one-core profile. Its two scalar
equations must be supplied by the product-screen tensor/flux reduction.
There is no positive-mean axiom: measured positive area and a continuous
pointwise nonnegative, nonzero pulse suffice. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology
namespace SAQG.Full.Gravity.ProductScreen

theorem actual_open_positive_mean_of_nonzero_pulse
    {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [Measure.IsOpenPosMeasure μ] (P : X→ℝ)
    (area : 0<μ.real univ) (hcont : Continuous P) (hint : Integrable P μ)
    (hP : ∀ x, 0≤P x) {light : X} (hlight : 0<P light) :
    0<(∫ x,P x ∂μ)/(μ.real univ) :=
  div_pos (integral_pos_of_integrable_nonneg_ne_zero hcont hint hP hlight.ne') area

/-- The nonzero area and height summands have opposite signs in a real dark
patch, while their sum in a lit patch equals the prescribed focusing. -/
theorem original_nonuniform_one_core_pulse_contrast
    {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [Measure.IsOpenPosMeasure μ] (P L : X→ℝ)
    (area : 0<μ.real univ) (hcont : Continuous P) (hint : Integrable P μ)
    (hP : ∀ x, 0≤P x) (dark light : X) (hdark : P dark=0) (hlight : 0<P light)
    (F A Acc : ℝ) (hF : 0<F) (hA : 0<A)
    (meanLaw : -4*F*A*Acc=(∫ x,P x ∂μ)/(μ.real univ))
    (contrastLaw : ∀ x,-F*L x=P x-(∫ x,P x ∂μ)/(μ.real univ)) :
    let mean := (∫ x,P x ∂μ)/(μ.real univ)
    Acc<0 ∧ 0<L dark ∧
    -2*Acc/A=mean/(2*F*A^2) ∧ 0<(-2*Acc/A) ∧
    -(L dark)/(2*A^2)= -(mean/(2*F*A^2)) ∧ -(L dark)/(2*A^2)<0 ∧
    -2*Acc/A-(L dark)/(2*A^2)=0 ∧
    -2*Acc/A-(L light)/(2*A^2)=P light/(2*F*A^2) ∧
    0<(-2*Acc/A-(L light)/(2*A^2)) := by
  let M := (∫ x,P x ∂μ)/(μ.real univ)
  change -4*F*A*Acc=M at meanLaw
  change ∀ x,-F*L x=P x-M at contrastLaw
  have hM : 0<M := actual_open_positive_mean_of_nonzero_pulse μ P area hcont hint hP hlight
  have hm1 : 0<4*F*A := by positivity
  have hd : 0<2*F*A^2 := by positivity
  have hAcc : Acc<0 := by
    by_contra! h
    have hm := mul_nonneg hm1.le h
    linarith only [hm,meanLaw,hM]
  have hLD := contrastLaw dark
  rw [hdark,zero_sub] at hLD
  have hLDpos : 0<L dark := by
    by_contra! h
    have hm := mul_nonpos_of_nonneg_of_nonpos hF.le h
    linarith only [hm,hLD,hM]
  have hArea : -2*Acc/A=M/(2*F*A^2) := by
    field_simp [hF.ne',hA.ne']
    linear_combination meanLaw
  have hHeight (x : X) : -(L x)/(2*A^2)=(P x-M)/(2*F*A^2) := by
    field_simp [hF.ne',hA.ne']
    linear_combination contrastLaw x
  have hD : -(L dark)/(2*A^2)= -(M/(2*F*A^2)) := by
    rw [hHeight,hdark,zero_sub,neg_div]
  have hDf : -2*Acc/A-(L dark)/(2*A^2)=0 := by
    rw [hArea,sub_eq_add_neg,←neg_div,hD,add_neg_cancel]
  have hLf : -2*Acc/A-(L light)/(2*A^2)=P light/(2*F*A^2) := by
    rw [hArea,sub_eq_add_neg,←neg_div,hHeight,←add_div,add_sub_cancel]
  exact ⟨hAcc,hLDpos,hArea,hArea.symm ▸ div_pos hM hd,hD,
    hD.symm ▸ neg_lt_zero.mpr (div_pos hM hd),hDf,hLf,
    hLf.symm ▸ div_pos hlight hd⟩

/-- Exact slope difference across a nonnegative, nonzero source pulse.
Only the interval before caustic is used; no approximation by A=1. -/
theorem original_nontrivial_pulse_exact_slope_memory
    (F : ℝ) (A M : ℝ→ℝ) (u₀ u₁ : ℝ) (hu : u₀<u₁) (hF : 0<F)
    (hA : ∀ u∈Icc u₀ u₁,0<A u)
    (cA : ContinuousOn A (Icc u₀ u₁)) (cM : ContinuousOn M (Icc u₀ u₁))
    (cDA : ContinuousOn (deriv A) (Icc u₀ u₁))
    (dDA : ∀ u∈Ioo u₀ u₁,DifferentiableAt ℝ (deriv A) u)
    (hM : ∀ u∈Icc u₀ u₁,0≤M u) (hMhit : ∃ u∈Icc u₀ u₁,0<M u)
    (meanLaw : ∀ u∈Ioo u₀ u₁,-4*F*A u*deriv (deriv A) u=M u)
    (initialRest : deriv A u₀=0) :
    deriv A u₁= -(1/(4*F))*(∫ u in u₀..u₁,M u/A u) ∧ deriv A u₁<0 := by
  let q := fun u=>M u/A u
  have cq : ContinuousOn q (Icc u₀ u₁) :=
    cM.div cA (fun u hu' => (hA u hu').ne')
  have hq : 0<∫ u in u₀..u₁,q u := by
    apply intervalIntegral.integral_pos hu cq
    · exact fun u hu' => div_nonneg (hM u (Ioc_subset_Icc_self hu'))
        (hA u (Ioc_subset_Icc_self hu')).le
    · obtain ⟨u,hu',hp⟩ := hMhit
      exact ⟨u,hu',div_pos hp (hA u hu')⟩
  have dA (u : ℝ) (hu' : u∈Ioo u₀ u₁) :
      HasDerivAt (deriv A) (-(1/(4*F))*q u) u := by
    have ha := hA u (Ioo_subset_Icc_self hu')
    have e := meanLaw u hu'
    have hx : deriv (deriv A) u= -(1/(4*F))*q u := by
      unfold q
      field_simp [hF.ne',ha.ne']
      linarith only [e]
    rw [←hx]
    exact (dDA u hu').hasDerivAt
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.le cDA dA
    ((continuousOn_const.mul cq).intervalIntegrable_of_Icc hu.le)
  rw [intervalIntegral.integral_const_mul,initialRest,sub_zero] at H
  exact ⟨H.symm, H ▸ mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hq⟩

#print axioms actual_open_positive_mean_of_nonzero_pulse
#print axioms original_nonuniform_one_core_pulse_contrast
#print axioms original_nontrivial_pulse_exact_slope_memory
end SAQG.Full.Gravity.ProductScreen
