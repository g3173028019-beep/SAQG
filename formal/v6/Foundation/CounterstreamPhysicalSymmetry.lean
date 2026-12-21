import Foundation.PhysicalCounterstreamGrowth

/-! Exact wavenumber reflection for a real retarded susceptibility and
original two-physical-leg symbol; real positive static contact is a
special case. The absolute value in the printed growth follows from
reality, rather than postulating a second independent root. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1300000
namespace SAQG.Foundation.CounterstreamMode
open Filter Complex
open scoped Topology ComplexConjugate
noncomputable section

def actualOpposedDet (T₁ T₂ Fp Fm : ℝ) (χ : ℂ→ℂ) (p : ℝ) (v : ℂ) : ℂ :=
  ((p:ℂ)^2*nullRibbonLeg 1 T₁ Fp v-χ ((p:ℂ)*v))*
  ((p:ℂ)^2*nullRibbonLeg (-1) T₂ Fm v-χ ((p:ℂ)*v))-(χ ((p:ℂ)*v))^2

theorem actualOpposedDet_reflect (T₁ T₂ Fp Fm : ℝ) (χ : ℂ→ℂ)
    (hr : ∀ z,χ (-conj z)=conj (χ z)) (p : ℝ) (v : ℂ) :
    actualOpposedDet T₁ T₂ Fp Fm χ (-p) (conj v)=
      conj (actualOpposedDet T₁ T₂ Fp Fm χ p v) := by
  have hReal (a T F : ℝ) :
      nullRibbonLeg a T F (conj v)=conj (nullRibbonLeg a T F v) := by
    have Two : conj (2:ℂ)=2 := by
      change conj ((2:ℝ):ℂ)=2
      rw [Complex.conj_ofReal]
      norm_num
    simp [nullRibbonLeg,map_pow,map_mul,map_sub,Complex.conj_ofReal,Two]
  have hχ : χ (((-p:ℝ):ℂ)*conj v)=conj (χ ((p:ℂ)*v)) := by
    rw [←hr]
    simp [map_mul]
  unfold actualOpposedDet
  rw [hχ,hReal,hReal]
  simp [map_sub,map_mul,map_pow,Complex.conj_ofReal,neg_sq]

theorem original_counterstream_bilateral_rate (T₁ T₂ Fp Fm : ℝ) (χ : ℂ→ℂ)
    (hA : 0<T₁+T₂+Fp+Fm) (hD : (T₁+T₂)^2<4*Fp*Fm)
    (hχ : ContDiffAt ℂ 1 χ 0) (hχ0 : χ 0≠0)
    (hReal : ∀ z,χ (-conj z)=conj (χ z)) :
    ∃ V : ℝ→ℂ,
      (∀ᶠ p : ℝ in 𝓝 0, actualOpposedDet T₁ T₂ Fp Fm χ p (V p)=0) ∧
      (∀ᶠ p : ℝ in 𝓝[≠] 0,0<((p:ℂ)*V p).im) ∧
      Tendsto (fun p : ℝ=>((p:ℂ)*V p).im/ |p|) (𝓝[≠] 0)
        (𝓝 (Real.sqrt (4*Fp*Fm-(T₁+T₂)^2)/(T₁+T₂+Fp+Fm))) := by
  obtain ⟨v,hv,hC,hr,_,_⟩ := original_actual_counterstream_finite_growth
    T₁ T₂ Fp Fm χ hA hD hχ hχ0
  let V (p : ℝ) := if 0≤p then v (p:ℂ) else conj (v ((-p:ℝ):ℂ))
  let j := growthSlope (T₁+T₂) Fp Fm
  have ⟨_,hRate,hPos⟩ := opposite_null_common_root (T₁+T₂) Fp Fm hA hD
  have A : ContinuousAt (fun p : ℝ=>((|p| : ℝ) : ℂ)) 0 :=
    Complex.continuous_ofReal.continuousAt.comp continuous_abs.continuousAt
  have A0 : (fun p : ℝ=>((|p| : ℝ) : ℂ)) 0=0 := by simp
  have AT : Tendsto (fun p : ℝ=>((|p| : ℝ) : ℂ)) (𝓝 0) (𝓝 0) := by rw [←A0]; exact A
  have EvR := AT.eventually hr
  have Ct : ContinuousAt (fun p : ℝ=>(v ((|p| : ℝ) : ℂ)).im) 0 :=
    Complex.continuous_im.continuousAt.comp ((show ContinuousAt v (0:ℂ) from hC.continuousAt).comp_of_eq A A0)
  have CtT : Tendsto (fun p : ℝ=>(v ((|p| : ℝ) : ℂ)).im) (𝓝 0) (𝓝 j.im) := by
    simpa [j,hv] using Ct.tendsto
  have Prod (p : ℝ) : ((p:ℂ)*V p).im = |p| * (v ((|p| : ℝ) : ℂ)).im := by
    by_cases H : 0≤p
    · simp [V,H,abs_of_nonneg H,Complex.mul_im]
    · have hp : p<0 := lt_of_not_ge H
      simp [V,H,abs_of_neg hp,Complex.mul_im]
  refine ⟨V,?_,?_,?_⟩
  · filter_upwards [EvR] with p h
    have K : actualOpposedDet T₁ T₂ Fp Fm χ |p| (v ((|p| : ℝ) : ℂ))=0 := h
    by_cases H : 0≤p
    · simpa [V,H,abs_of_nonneg H] using K
    · have hp : p<0 := lt_of_not_ge H
      rw [abs_of_neg hp] at K
      simp only [V,H,ite_false]
      have E := actualOpposedDet_reflect T₁ T₂ Fp Fm χ hReal (-p) (v ((-p:ℝ):ℂ))
      rw [K,map_zero] at E
      simpa only [neg_neg] using E
  · have P : ∀ᶠ p : ℝ in 𝓝[≠] 0, 0<(v ((|p| : ℝ) : ℂ)).im :=
      (CtT.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hPos)
    filter_upwards [P,self_mem_nhdsWithin] with p hp hne
    rw [Prod]
    exact mul_pos (abs_pos.mpr (show p≠0 from hne)) hp
  · rw [←hRate]
    apply (CtT.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with p hp
    have H : |p|≠0 := abs_ne_zero.mpr (show p≠0 from hp)
    rw [Prod,mul_div_cancel_left₀ _ H]

#print axioms actualOpposedDet_reflect
#print axioms original_counterstream_bilateral_rate
end
end SAQG.Foundation.CounterstreamMode
