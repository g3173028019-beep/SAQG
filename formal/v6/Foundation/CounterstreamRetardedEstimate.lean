import Foundation.DynamicContactCommonBranch

/-! Source §4.12: apply the actual continuity of the simple retarded
branch to get the quantitative common correction with the same positive
measured zero-frequency stiffness, rather than prescribing new bounds. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace SAQG.Foundation.CounterstreamMode
open Filter Complex
open scoped Topology
noncomputable section

theorem original_actual_retarded_contact_order_four (d₁ d₂ χ : ℂ→ℂ)
    (v₀ a : ℂ) (g₀ : ℝ) (hg : 0<g₀) (hχ₀ : χ 0=(g₀:ℂ))
    (h₁ : ContDiffAt ℂ 1 d₁ v₀) (h₂ : ContDiffAt ℂ 1 d₂ v₀)
    (hχ : ContDiffAt ℂ 1 χ 0) (ha : a≠0)
    (h₀ : d₁ v₀+d₂ v₀=0)
    (hd : HasDerivAt (fun v=>d₁ v+d₂ v) a v₀) :
    ∃ V : ℂ→ℂ, V 0=v₀ ∧ ContDiffAt ℂ 1 V 0 ∧
      ∃ C : ℝ, 0<C ∧ ∀ᶠ p : ℝ in 𝓝 0,
        let D₁ := (p:ℂ)^2*d₁ (V (p:ℂ))
        let D₂ := (p:ℂ)^2*d₂ (V (p:ℂ))
        let R := χ ((p:ℂ)*V (p:ℂ))
        (D₁-R)*(D₂-R)-R^2=0 ∧ ‖D₁+D₂‖≤C*p^4/g₀ := by
  have hZ : χ 0≠0 := by rw [hχ₀]; exact Complex.ofReal_ne_zero.mpr hg.ne'
  obtain ⟨V,V₀,VC,VR⟩ := actual_retarded_contact_regular_common_root d₁ d₂ χ v₀ a
    h₁ h₂ hχ hZ ha h₀ hd
  let C₁ := ‖d₁ v₀‖+1
  let C₂ := ‖d₂ v₀‖+1
  have vp : ContinuousAt (fun p : ℝ=>V (p:ℂ)) 0 := by
    apply (VC.continuousAt.comp_of_eq Complex.continuous_ofReal.continuousAt ?_)
    simp
  have vk : (fun p : ℝ=>V (p:ℂ)) 0=v₀ := by simpa using V₀
  have A₁ : ContinuousAt (fun p : ℝ=>‖d₁ (V (p:ℂ))‖) 0 :=
    (h₁.continuousAt.comp_of_eq vp vk).norm
  have A₂ : ContinuousAt (fun p : ℝ=>‖d₂ (V (p:ℂ))‖) 0 :=
    (h₂.continuousAt.comp_of_eq vp vk).norm
  have P₁ : ∀ᶠ p : ℝ in 𝓝 0,‖d₁ (V (p:ℂ))‖<C₁ := by
    apply A₁ (Iio_mem_nhds ?_)
    change ‖d₁ ((fun p : ℝ=>V (p:ℂ)) 0)‖<_
    rw [vk]
    exact lt_add_of_pos_right _ (by norm_num : (0:ℝ)<1)
  have P₂ : ∀ᶠ p : ℝ in 𝓝 0,‖d₂ (V (p:ℂ))‖<C₂ := by
    apply A₂ (Iio_mem_nhds ?_)
    change ‖d₂ ((fun p : ℝ=>V (p:ℂ)) 0)‖<_
    rw [vk]
    exact lt_add_of_pos_right _ (by norm_num : (0:ℝ)<1)
  have Q : ContinuousAt (fun p : ℝ=>(p:ℂ)*V (p:ℂ)) 0 :=
    Complex.continuous_ofReal.continuousAt.mul vp
  have AQ : ContinuousAt (fun p : ℝ=>‖χ ((p:ℂ)*V (p:ℂ))‖) 0 :=
    (hχ.continuousAt.comp_of_eq Q (by simp)).norm
  have PQ : ∀ᶠ p : ℝ in 𝓝 0,g₀/2<‖χ ((p:ℂ)*V (p:ℂ))‖ := by
    apply AQ (Ioi_mem_nhds ?_)
    change g₀/2<‖χ ((0:ℂ)*V 0)‖
    rw [zero_mul,hχ₀,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg]
    exact half_lt_self hg
  have co : ContinuousAt (fun p : ℝ=>(p:ℂ)) 0 := Complex.continuous_ofReal.continuousAt
  have co0 : ((0:ℝ):ℂ)=0 := Complex.ofReal_zero
  have cT := co.tendsto
  rw [co0] at cT
  have RV := cT.eventually VR
  refine ⟨V,V₀,VC,2*C₁*C₂,(by dsimp [C₁,C₂]; positivity),?_⟩
  filter_upwards [RV,P₁,P₂,PQ] with p hV h₁p h₂p hgP
  refine ⟨hV,?_⟩
  have S (a : ℂ) : ‖(p:ℂ)^2*a‖=‖a‖*p^2 := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_comm]
  have h₁p' : ‖(p:ℂ)^2*d₁ (V (p:ℂ))‖≤C₁*p^2 := by
    rw [S]
    exact mul_le_mul_of_nonneg_right h₁p.le (sq_nonneg p)
  have h₂p' : ‖(p:ℂ)^2*d₂ (V (p:ℂ))‖≤C₂*p^2 := by
    rw [S]
    exact mul_le_mul_of_nonneg_right h₂p.le (sq_nonneg p)
  have B := actual_retarded_contact_common_order_four _ _ _ (g₀/2) C₁ C₂ p
    (half_pos hg) hgP.le h₁p' h₂p' hV
  convert B using 1
  field_simp [hg.ne']

#print axioms original_actual_retarded_contact_order_four
end
end SAQG.Foundation.CounterstreamMode
