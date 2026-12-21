import Foundation.DynamicContactCommonBranch

/-! Original two physical legs, and the actual positive growth rate
of a finite contact, rather than only a root of the limiting symbol. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
namespace SAQG.Foundation.CounterstreamMode
open Filter Complex
open scoped Topology
noncomputable section

def nullRibbonLeg (sgn T F : ℝ) (v : ℂ) : ℂ :=
  (T+F : ℝ)*v^2-2*(sgn*F : ℝ)*v+(F-T : ℝ)

theorem nullRibbonLegs_sum (T₁ T₂ Fpos Fneg : ℝ) (v : ℂ) :
    nullRibbonLeg 1 T₁ Fpos v+nullRibbonLeg (-1) T₂ Fneg v=
      nullCommon (T₁+T₂) Fpos Fneg v := by
  unfold nullRibbonLeg nullCommon
  push_cast
  ring

theorem actual_opposite_null_root_simple (T₁ T₂ Fpos Fneg : ℝ)
    (hA : 0<T₁+T₂+Fpos+Fneg) (_hD : (T₁+T₂)^2<4*Fpos*Fneg) :
    HasDerivAt (fun v=>nullRibbonLeg 1 T₁ Fpos v+nullRibbonLeg (-1) T₂ Fneg v)
      (2*Complex.I*(Real.sqrt (4*Fpos*Fneg-(T₁+T₂)^2) : ℝ))
      (growthSlope (T₁+T₂) Fpos Fneg) := by
  let A : ℝ := T₁+T₂+Fpos+Fneg
  let B : ℝ := Fpos-Fneg
  let K : ℝ := Real.sqrt (4*Fpos*Fneg-(T₁+T₂)^2)
  let v := growthSlope (T₁+T₂) Fpos Fneg
  have hA' : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have hv : (A : ℂ)*v=(B : ℂ)+Complex.I*(K : ℂ) := by
    change (A : ℂ)*(((B : ℂ)+Complex.I*(K : ℂ))/(A : ℂ))=_
    field_simp
  simp_rw [nullRibbonLegs_sum]
  have h₁ : HasDerivAt (fun y : ℂ=>(A : ℂ)*y^2-2*(B : ℂ)*y+(Fpos+Fneg-(T₁+T₂) : ℝ))
      ((A : ℂ)*(2*v)-2*(B : ℂ)) v := by
    have dp := (((hasDerivAt_id v).pow 2).const_mul (A : ℂ))
    have dl := (hasDerivAt_id v).const_mul (2*(B : ℂ))
    convert (dp.sub dl).add_const ((Fpos+Fneg-(T₁+T₂) : ℝ) : ℂ) using 1 <;> norm_num
  have he : (A : ℂ)*(2*v)-2*(B : ℂ)=2*Complex.I*(K : ℂ) := by
    linear_combination 2*hv
  rw [he] at h₁
  exact h₁

theorem original_actual_counterstream_finite_growth
    (T₁ T₂ Fpos Fneg : ℝ) (χ : ℂ→ℂ)
    (hA : 0<T₁+T₂+Fpos+Fneg) (hD : (T₁+T₂)^2<4*Fpos*Fneg)
    (hχ : ContDiffAt ℂ 1 χ 0) (hχ0 : χ 0≠0) :
    ∃ v : ℂ→ℂ, v 0=growthSlope (T₁+T₂) Fpos Fneg ∧
      ContDiffAt ℂ 1 v 0 ∧
      (∀ᶠ p in 𝓝 (0:ℂ),
        (p^2*nullRibbonLeg 1 T₁ Fpos (v p)-χ (p*v p))*
          (p^2*nullRibbonLeg (-1) T₂ Fneg (v p)-χ (p*v p))-(χ (p*v p))^2=0) ∧
      Tendsto (fun p : ℝ=>(v (p:ℂ)).im) (𝓝[Set.Ioi 0] 0)
        (𝓝 (Real.sqrt (4*Fpos*Fneg-(T₁+T₂)^2)/(T₁+T₂+Fpos+Fneg))) ∧
      ∀ᶠ p : ℝ in 𝓝[Set.Ioi 0] 0,
        0 < ((p:ℂ)*v (p:ℂ)).im ∧ ((p:ℂ)*v (p:ℂ)).im/|p|=(v (p:ℂ)).im := by
  let v₀ := growthSlope (T₁+T₂) Fpos Fneg
  have ⟨Hroot,Hrate,Him⟩ := opposite_null_common_root (T₁+T₂) Fpos Fneg hA hD
  let a : ℂ := 2*Complex.I*(Real.sqrt (4*Fpos*Fneg-(T₁+T₂)^2) : ℝ)
  have a0 : a≠0 := mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hD)).ne')
  have d₁ : ContDiff ℂ 1 (nullRibbonLeg 1 T₁ Fpos) := by unfold nullRibbonLeg; fun_prop
  have d₂ : ContDiff ℂ 1 (nullRibbonLeg (-1) T₂ Fneg) := by unfold nullRibbonLeg; fun_prop
  obtain ⟨v,h0,hC,hroot⟩ := actual_retarded_contact_regular_common_root
    (nullRibbonLeg 1 T₁ Fpos) (nullRibbonLeg (-1) T₂ Fneg) χ v₀ a
    d₁.contDiffAt d₂.contDiffAt hχ hχ0 a0
    (by rw [nullRibbonLegs_sum]; exact Hroot)
    (actual_opposite_null_root_simple T₁ T₂ Fpos Fneg hA hD)
  have hc : ContinuousAt (fun p : ℝ=>(p:ℂ)) 0 := Complex.continuous_ofReal.continuousAt
  have hcv : ContinuousAt v ((0:ℝ):ℂ) := by simpa only [Complex.ofReal_zero] using hC.continuousAt
  have hv : ContinuousAt (fun p : ℝ=>(v (p:ℂ)).im) 0 :=
    Complex.continuous_im.continuousAt.comp (hcv.comp hc)
  have ht : Tendsto (fun p : ℝ=>(v (p:ℂ)).im) (𝓝 0) (𝓝 v₀.im) := by
    simpa only [Complex.ofReal_zero,h0] using hv.tendsto
  refine ⟨v,h0,hC,hroot,?_ ,?_⟩
  · rw [←Hrate]; exact ht.mono_left nhdsWithin_le_nhds
  · have Hp : ∀ᶠ p : ℝ in 𝓝[Set.Ioi 0] 0, 0<p :=
      self_mem_nhdsWithin
    have Hplus : ∀ᶠ p : ℝ in 𝓝[Set.Ioi 0] 0, 0<(v (p:ℂ)).im :=
      (ht.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds Him)
    filter_upwards [Hp,Hplus] with p hp Hpos
    have hi : ((p:ℂ)*v (p:ℂ)).im=p*(v (p:ℂ)).im := by simp [Complex.mul_im]
    rw [hi,abs_of_pos hp]
    exact ⟨mul_pos hp Hpos,by field_simp [hp.ne']⟩

#print axioms nullRibbonLegs_sum
#print axioms original_actual_counterstream_finite_growth
end
end SAQG.Foundation.CounterstreamMode
