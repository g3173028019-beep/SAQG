import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! RECOVERY DRAFT: independently reconstructed genuine closed-screen
mean/contrast split, post-pulse sign and axial coordinate gauge. The exact
pre-reset source bytes and compilation are not asserted. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace SAQG.Full.Gravity.ProductScreen

theorem actual_screen_area_scales (A h₀₀ h₀₁ h₁₀ h₁₁ : ℝ) :
    Real.sqrt ((A^2*h₀₀)*(A^2*h₁₁)-(A^2*h₀₁)*(A^2*h₁₀))=
      A^2*Real.sqrt (h₀₀*h₁₁-h₀₁*h₁₀) := by
  have h : (A^2*h₀₀)*(A^2*h₁₁)-(A^2*h₀₁)*(A^2*h₁₀)=
      (A^2)^2*(h₀₀*h₁₁-h₀₁*h₁₀) := by ring
  rw [h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]

variable {X : Type} [MeasurableSpace X]

def quietArea (μ : Measure X) : ℝ := (μ Set.univ).toReal

def quietMean (μ : Measure X) (f : X→ℝ) : ℝ :=
  (∫ x,f x ∂μ)/quietArea μ

theorem actual_closed_screen_split (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : 0<quietArea μ) (F a b : ℝ) (P L : X→ℝ)
    (hLap : Integrable L μ) (hFlux : (∫ x,L x ∂μ)=0)
    (law : ∀ x,-4*F*a*b-F*L x=P x) :
    -4*F*a*b=quietMean μ P ∧ ∀ x,-F*L x=P x-quietMean μ P := by
  let q : ℝ := -4*F*a*b
  have hRewrite : P=(fun x=>q-F*L x) := funext fun x=>(law x).symm
  have hconst : Integrable (fun _ : X=>q) μ := integrable_const _
  have hLin : Integrable (fun x=>F*L x) μ := hLap.const_mul _
  have hInt : (∫ x,P x ∂μ)=quietArea μ*q := by
    rw [hRewrite,integral_sub hconst hLin,integral_const,integral_const_mul,hFlux,mul_zero,sub_zero]
    rfl
  have hMean : quietMean μ P=q := by
    rw [quietMean,hInt]
    field_simp [hμ.ne']
  refine ⟨hMean.symm,fun x=>?_⟩
  rw [hMean]
  linear_combination law x

theorem actual_rigid_closed_no_positive_solution (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : 0<quietArea μ) (F : ℝ) (P L : X→ℝ)
    (hLap : Integrable L μ) (hFlux : (∫ x,L x ∂μ)=0) (hP : 0<quietMean μ P)
    (law : ∀ x,-F*L x=P x) : False := by
  have h := (actual_closed_screen_split μ hμ F 1 0 P L hLap hFlux
    (fun x=>by simpa only [mul_zero,zero_sub,neg_mul] using law x)).1
  simp only [mul_zero] at h
  exact (ne_of_gt hP) h.symm

theorem actual_positive_pulse_leaves_negative_expansion
    (A P : ℝ→ℝ) (F u₀ u₁ : ℝ) (hF : 0<F) (hu : u₀<u₁)
    (hA : ContDiff ℝ 2 A) (hApos : ∀ u, 0<A u)
    (hP : Continuous P) (hn : ∀ u∈Icc u₀ u₁,0≤P u)
    (hSome : ∃ u∈Ioo u₀ u₁,0<P u) (hinitial : deriv A u₀=0)
    (law : ∀ u∈Icc u₀ u₁,-4*F*A u*deriv (deriv A) u=P u) :
    deriv A u₁<0 := by
  let B : ℝ→ℝ := fun u=>P u/(4*F*A u)
  have hd : ContDiff ℝ 1 (deriv A) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) A from hA)).2.2
  have hbPos (u : ℝ) : 0<4*F*A u := mul_pos (mul_pos (by norm_num) hF) (hApos u)
  have hc : Continuous B :=
    hP.div ((continuous_const.mul hA.continuous) :
      Continuous (fun u=>4*F*A u)) (fun u=>(hbPos u).ne')
  have hD (u : ℝ) (hu' : u∈uIcc u₀ u₁) :
      HasDerivAt (deriv A) (-B u) u := by
    rw [uIcc_of_le hu.le] at hu'
    have he : deriv (deriv A) u=-B u := by
      have h := law u hu'
      unfold B
      rw [←neg_div]
      apply (eq_div_iff (hbPos u).ne').2
      linear_combination -h
    simpa only [he] using (hd.differentiable (by decide) u).hasDerivAt
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    (hc.neg.intervalIntegrable (μ:=volume) u₀ u₁)
  have hb : 0<∫ u in u₀..u₁,B u := by
    apply intervalIntegral.integral_pos hu hc.continuousOn
    · intro u hu'; exact div_nonneg (hn u (Set.Ioc_subset_Icc_self hu')) (hbPos u).le
    · obtain ⟨u,hu',hp⟩ := hSome
      exact ⟨u,Set.Ioo_subset_Icc_self hu',div_pos hp (hbPos u)⟩
  rw [intervalIntegral.integral_neg,hinitial,sub_zero] at hh
  linarith

theorem actual_quiet_post_pulse_slope (g : ℝ→ℝ) (a b : ℝ)
    (law : ∀ u∈uIcc a b, HasDerivAt g 0 u) :
    g b=g a := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt law
    (continuous_const.intervalIntegrable (μ:=volume) a b)
  rw [intervalIntegral.integral_zero] at h
  linarith

theorem actual_height_shift_axial_line (H δ du dr : ℝ) :
    -2*du*(dr+δ*du/2)+(H+δ)*du^2=-2*du*dr+H*du^2 := by ring

theorem actual_any_constant_height_is_gauge (C : ℝ→ℝ) (hC : Continuous C) (u : ℝ) :
    HasDerivAt (fun t=>∫ x in (0:ℝ)..t,C x/2) (C u/2) u := by
  have h := hC.div_const 2
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

#print axioms actual_screen_area_scales
#print axioms actual_closed_screen_split
#print axioms actual_rigid_closed_no_positive_solution
#print axioms actual_positive_pulse_leaves_negative_expansion
#print axioms actual_quiet_post_pulse_slope
#print axioms actual_height_shift_axial_line
#print axioms actual_any_constant_height_is_gauge
end SAQG.Full.Gravity.ProductScreen
