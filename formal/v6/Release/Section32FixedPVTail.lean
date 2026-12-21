import Release.Section32CenteredPVDini

/-! The genuine fixed high tail is C¹ at every center strictly below its
cutoff, from the actual weighted integrability alone. None of its upper
bands or thresholds are differentiated as density functions. -/
namespace SAQG.Release.Section32
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

def fixedPVTail (f : ℝ→ℝ) (b s : ℝ) : ℝ :=
  ∫ y in Ici b,f y/(y-s)

def fixedPVTailSlope (f : ℝ→ℝ) (b s : ℝ) : ℝ :=
  ∫ y in Ici b,f y/(y-s)^2

private theorem quotient_far_bound (f : ℝ→ℝ) (x y r B : ℝ)
    (R : 0<r) (X : |x|≤B) (Y : r≤y-x) :
    ‖f y/(y-x)‖≤ (1+(1+B)/r)*‖f y/(1+|y|)‖ := by
  have Z : 0<y-x := R.trans_le Y
  have H : |y|≤y-x+B := by
    have T := abs_add_le (y-x) x
    rw [sub_add_cancel,abs_of_pos Z] at T
    linarith
  have B₀ : 0≤B := (abs_nonneg x).trans X
  have R₁ : 1≤(y-x)/r := (le_div_iff₀ R).2 (by simpa using Y)
  have A : 1+|y|≤(1+(1+B)/r)*(y-x) := by
    have M := mul_le_mul_of_nonneg_left R₁ (show 0≤1+B by positivity)
    calc
      _ ≤ y-x+(1+B) := by linarith
      _ ≤ y-x+(1+B)*((y-x)/r) := by linarith
      _ = _ := by ring
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,abs_of_pos Z,
    abs_of_pos (show 0<1+|y| by positivity)]
  apply (div_le_iff₀ Z).2
  calc
    |f y|=(|f y|/(1+|y|))*(1+|y|) := by field_simp
    _ ≤ (|f y|/(1+|y|))*((1+(1+B)/r)*(y-x)) :=
      mul_le_mul_of_nonneg_left A (by positivity)
    _ = _ := by ring

theorem actual_fixed_pv_tail_C1 (f : ℝ→ℝ) (F : Measurable f)
    (W : Integrable (fun y=>f y/(1+|y|))) (b s : ℝ) (S : s<b) :
    HasDerivAt (fixedPVTail f b) (fixedPVTailSlope f b s) s ∧
      ContDiffAt ℝ 1 (fixedPVTail f b) s := by
  let μ : Measure ℝ := volume.restrict (Ici b)
  let r := (b-s)/2
  have R : 0<r := by unfold r; linarith
  let J : Set ℝ := Ioo (s-r) (s+r)
  let B := |s|+r
  let C := 1+(1+B)/r
  let g : ℝ→ℝ→ℝ := fun x y=>f y/(y-x)
  let g' : ℝ→ℝ→ℝ := fun x y=>f y/(y-x)^2
  have JS : s∈J := ⟨by linarith,by linarith⟩
  have sep (x y : ℝ) (X : x∈J) (Y : y∈Ici b) : r≤y-x := by
    change b≤y at Y
    change s-r<x ∧ x<s+r at X
    unfold r at X ⊢
    linarith [X.2]
  have absB (x : ℝ) (X : x∈J) : |x|≤B := by
    change s-r<x ∧ x<s+r at X
    have T : |x-s|≤r := abs_le.2 ⟨by linarith [X.1],by linarith [X.2]⟩
    have H := abs_add_le (x-s) s
    rw [sub_add_cancel] at H
    unfold B
    linarith
  have mg (x : ℝ) : AEStronglyMeasurable (g x) μ :=
    (F.div (by fun_prop)).aestronglyMeasurable
  have mg' (x : ℝ) : AEStronglyMeasurable (g' x) μ :=
    (F.div (by fun_prop)).aestronglyMeasurable
  have WI : Integrable (fun y=>f y/(1+|y|)) μ := W.restrict
  have G (x : ℝ) (X : x∈J) : Integrable (g x) μ := by
    apply (WI.norm.const_mul C).mono' (mg x)
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ici b) measurableSet_Ici] with y Y
    exact quotient_far_bound f x y r B R (absB x X) (sep x y X Y)
  have G' (x y : ℝ) (X : x∈J) (Y : y∈Ici b) :
      ‖g' x y‖≤(C/r)*‖f y/(1+|y|)‖ := by
    have Z : 0<y-x := R.trans_le (sep x y X Y)
    have t : g' x y=g x y/(y-x) := by unfold g g'; rw [div_div,← pow_two]
    rw [t,norm_div,Real.norm_of_nonneg Z.le]
    apply (div_le_iff₀ Z).2
    have Cz : 0≤C := by
      have : 0≤B := by unfold B; positivity
      unfold C
      positivity
    have A := quotient_far_bound f x y r B R (absB x X) (sep x y X Y)
    calc
      _ ≤ C*‖f y/(1+|y|)‖ := A
      _ = ((C/r)*‖f y/(1+|y|)‖)*r := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (sep x y X Y) (by positivity)
  have bound : Integrable (fun y=>(C/r)*‖f y/(1+|y|)‖) μ := WI.norm.const_mul _
  have bound' : ∀ᵐ y ∂μ,∀ x∈J, ‖g' x y‖≤(C/r)*‖f y/(1+|y|)‖ := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ici b) measurableSet_Ici] with y Y x X
    exact G' x y X Y
  have D : ∀ᵐ y ∂μ,∀ x∈J,HasDerivAt (g · y) (g' x y) x := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ici b) measurableSet_Ici] with y Y x X
    have Z : (y-x)≠0 := (R.trans_le (sep x y X Y)).ne'
    have D := (hasDerivAt_const x (f y)).div ((hasDerivAt_id x).const_sub y) Z
    change HasDerivAt ((fun _ : ℝ=>f y) / (fun t=>y-id t)) (f y/(y-x)^2) x
    simpa only [zero_mul,mul_neg_one,zero_sub,neg_neg,id_eq] using D
  have DD (x : ℝ) (X : x∈J) : HasDerivAt (fixedPVTail f b) (fixedPVTailSlope f b x) x :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds X)
      (.of_forall mg) (G x X) (mg' x) bound' bound D).2
  have CJ (x : ℝ) (X : x∈J) : ContinuousAt (fixedPVTailSlope f b) x := by
    change Tendsto (fun x : ℝ=>∫ y,g' x y ∂μ) (𝓝 x) (𝓝 (∫ y,g' x y ∂μ))
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall mg') ?_ bound ?_
    · filter_upwards [isOpen_Ioo.mem_nhds X] with t T
      exact bound'.mono (fun y Y=>Y t T)
    · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ici b) measurableSet_Ici] with y Y
      have H : ContinuousAt (fun t : ℝ=>(y-t)^2) x := by fun_prop
      exact ((continuousAt_const : ContinuousAt (fun _ : ℝ=>f y) x).div H
        (pow_ne_zero 2 (R.trans_le (sep x y X Y)).ne')).tendsto
  refine ⟨DD s JS,?_⟩
  rw [show (1:ℕ∞ω)=(0:ℕ)+1 by simp,contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun t=>ContinuousLinearMap.smulRight (1:ℝ→L[ℝ] ℝ) (fixedPVTailSlope f b t),
    ⟨J,isOpen_Ioo.mem_nhds JS,fun t T=>(DD t T).hasFDerivAt⟩,contDiffAt_zero.2 ?_⟩
  refine ⟨J,isOpen_Ioo.mem_nhds JS,fun t T=>?_⟩
  exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (1:ℝ→L[ℝ] ℝ)).continuous.continuousAt.comp
    (CJ t T)).continuousWithinAt

#print axioms actual_fixed_pv_tail_C1
end
end SAQG.Release.Section32
