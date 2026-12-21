import Release.Section32CenteredPVDini
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Discharge the integrated Dini criterion concretely for a half-Hölder
density derivative, including the true integrable reciprocal-square-root
majorant and C¹ dependence on the principal-value center. -/
namespace SAQG.Release.Section32
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem reciprocal_sqrt_abs_integrable (r : ℝ) (R : 0<r) :
    IntegrableOn (fun u : ℝ=>(Real.sqrt |u|)⁻¹) (Ioo (-r) r) := by
  have T : IntervalIntegrable (fun u : ℝ=>u^(-(1/2:ℝ))) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have P : IntervalIntegrable (fun u : ℝ=>(Real.sqrt u)⁻¹) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le R.le] at T ⊢
    apply T.congr_fun _ measurableSet_Ioo
    intro u U
    change u^(-(1/2:ℝ))=(Real.sqrt u)⁻¹
    rw [Real.rpow_neg U.1.le,Real.sqrt_eq_rpow]
  have M := (IntervalIntegrable.iff_comp_neg (f:=fun u : ℝ=>(Real.sqrt u)⁻¹)).1 P
  have N : IntervalIntegrable (fun u : ℝ=>(Real.sqrt |u|)⁻¹) volume (-r) 0 := by
    have MM : IntervalIntegrable (fun u : ℝ=>(Real.sqrt (-u))⁻¹) volume (-r) 0 := by
      simpa only [neg_zero] using M.symm
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : -r≤0)] at MM
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : -r≤0)]
    apply MM.congr_fun _ measurableSet_Ioo
    intro u U
    change (Real.sqrt (-u))⁻¹=(Real.sqrt |u|)⁻¹
    rw [abs_of_neg U.2]
  have P' : IntervalIntegrable (fun u : ℝ=>(Real.sqrt |u|)⁻¹) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le R.le] at P ⊢
    apply P.congr_fun _ measurableSet_Ioo
    intro u U
    change (Real.sqrt u)⁻¹=(Real.sqrt |u|)⁻¹
    rw [abs_of_pos U.1]
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : -r≤r)).1 (N.trans P')

theorem actual_translated_pv_core_C1_of_half_holder
    (f f' : ℝ→ℝ) (c r k : ℝ) (R : 0<r) (_K : 0≤k)
    (F : Measurable f) (F' : Measurable f')
    (D : ∀ x∈Ioo (c-2*r) (c+2*r),HasDerivAt f (f' x) x)
    (A : ContinuousOn f' (Ioo (c-2*r) (c+2*r)))
    (I : ∀ x∈Ioo (c-r) (c+r),IntegrableOn (fun u=>(f (x+u)-f x)/u) (Ioo (-r) r))
    (H : ∀ x∈Ioo (c-2*r) (c+2*r),∀ y∈Ioo (c-2*r) (c+2*r),
      |f' x-f' y|≤k*Real.sqrt |x-y|) :
    ContDiffOn ℝ 1 (translatedPVCore f r) (Ioo (c-r) (c+r)) := by
  let μ : Measure ℝ := volume.restrict (Ioo (-r) r)
  let J := Ioo (c-r) (c+r)
  let J' := Ioo (c-2*r) (c+2*r)
  let major : ℝ→ℝ := fun u=>k*(Real.sqrt |u|)⁻¹
  let integrand : ℝ→ℝ→ℝ := fun x u=>(f' (x+u)-f' x)/u
  have B : Integrable major μ := (reciprocal_sqrt_abs_integrable r R).const_mul k
  have W (x u : ℝ) (X : x∈J) (U : u∈Ioo (-r) r) : x∈J' ∧ x+u∈J' := by
    change c-r<x ∧ x<c+r at X
    change -r<u ∧ u<r at U
    exact ⟨⟨by linarith [X.1],by linarith [X.2]⟩,
      ⟨by linarith [X.1,U.1],by linarith [X.2,U.2]⟩⟩
  have Q : ∀ᵐ u ∂μ,∀ x∈J, ‖integrand x u‖≤major u := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (-r) r) measurableSet_Ioo] with u U x X
    obtain ⟨X',Y'⟩ := W x u X U
    by_cases Z : u=0
    · simp [Z,integrand,major]
    have A := H (x+u) Y' x X'
    rw [add_sub_cancel_left] at A
    have U₀ : 0 < |u| := abs_pos.2 Z
    have U₁ : 0<Real.sqrt |u| := Real.sqrt_pos.2 U₀
    unfold integrand major
    rw [Real.norm_eq_abs,abs_div]
    apply (div_le_iff₀ U₀).2
    calc
      _ ≤ k*Real.sqrt |u| := A
      _ = k*(Real.sqrt |u|)⁻¹*|u| := by
        field_simp [U₁.ne']
        have S := Real.sq_sqrt (abs_nonneg u)
        nlinarith [S,congrArg (fun z=>k*z) S]
  have DD (x : ℝ) (X : x∈J) : HasDerivAt (translatedPVCore f r) (translatedPVCore f' r x) x :=
    actual_translated_pv_core_hasDerivAt f f' major c x r F F' X D (I x X) B Q
  have CC (x : ℝ) (X : x∈J) : ContinuousAt (translatedPVCore f' r) x := by
    change Tendsto (fun x : ℝ=>∫ u,integrand x u ∂μ) (𝓝 x) (𝓝 (∫ u,integrand x u ∂μ))
    refine tendsto_integral_filter_of_dominated_convergence major ?_ ?_ B ?_
    · exact .of_forall (fun t=>(((F'.comp (measurable_const.add measurable_id)).sub
        measurable_const).div measurable_id).aestronglyMeasurable)
    · filter_upwards [isOpen_Ioo.mem_nhds X] with t T
      exact Q.mono (fun u U=>U t T)
    · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (-r) r) measurableSet_Ioo] with u U
      obtain ⟨X',Y'⟩ := W x u X U
      have C₁ := (A x X').continuousAt (isOpen_Ioo.mem_nhds X')
      have C₂ := (A (x+u) Y').continuousAt (isOpen_Ioo.mem_nhds Y')
      have CX : ContinuousAt (fun t : ℝ=>f' (t+u)) x :=
        C₂.comp' (f:=fun t : ℝ=>t+u) (x:=x) (continuousAt_id.add continuousAt_const)
      exact ((CX.sub C₁).div_const u).tendsto
  intro x X
  apply ContDiffAt.contDiffWithinAt
  rw [show (1:ℕ∞ω)=(0:ℕ)+1 by simp,contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun t=>ContinuousLinearMap.smulRight (1:ℝ→L[ℝ] ℝ) (translatedPVCore f' r t),
    ⟨J,isOpen_Ioo.mem_nhds X,fun t T=>(DD t T).hasFDerivAt⟩,contDiffAt_zero.2 ?_⟩
  refine ⟨J,isOpen_Ioo.mem_nhds X,fun t T=>?_⟩
  exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (1:ℝ→L[ℝ] ℝ)).continuous.continuousAt.comp
    (CC t T)).continuousWithinAt

#print axioms reciprocal_sqrt_abs_integrable
#print axioms actual_translated_pv_core_C1_of_half_holder
end
end SAQG.Release.Section32
