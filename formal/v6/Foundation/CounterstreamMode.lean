import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! §4's original gapped relative-contact determinant and the actual
opposite-null-stream limiting normal symbol. The growing common root of
the limiting symbol is not yet a claim of uniform finite-contact growth. -/
namespace SAQG.Foundation.CounterstreamMode
open Complex
noncomputable section

def nullCommon (T Fpos Fneg : ℝ) (v : ℂ) : ℂ :=
  ((T+Fpos+Fneg : ℝ):ℂ)*v^2 - 2*((Fpos-Fneg : ℝ):ℂ)*v + ((Fpos+Fneg-T : ℝ):ℂ)

def growthSlope (T Fpos Fneg : ℝ) : ℂ :=
  (((Fpos-Fneg : ℝ):ℂ) + Complex.I * (Real.sqrt (4*Fpos*Fneg-T^2) : ℂ)) /
    ((T+Fpos+Fneg : ℝ):ℂ)

theorem common_contact_order_four (d₁ d₂ : ℂ) (g C₁ C₂ p : ℝ) (hg : 0<g)
    (h₁ : ‖d₁‖ ≤ C₁*p^2) (h₂ : ‖d₂‖ ≤ C₂*p^2)
    (he : (d₁-(g:ℂ))*(d₂-(g:ℂ))-(g:ℂ)^2=0) :
    ‖d₁+d₂‖ ≤ C₁*C₂*p^4/g := by
  have hgn : (g:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have hd : (d₁+d₂)*(g:ℂ)=d₁*d₂ := by linear_combination -he
  have h := congrArg norm hd
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg] at h
  apply (le_div_iff₀ hg).2
  rw [h]
  calc
    ‖d₁‖*‖d₂‖ ≤ (C₁*p^2)*(C₂*p^2) :=
      mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)
    _ = _ := by ring

theorem opposite_null_common_root (T Fpos Fneg : ℝ)
    (ha : 0<T+Fpos+Fneg) (hd : T^2<4*Fpos*Fneg) :
    nullCommon T Fpos Fneg (growthSlope T Fpos Fneg) = 0 ∧
      (growthSlope T Fpos Fneg).im = Real.sqrt (4*Fpos*Fneg-T^2)/(T+Fpos+Fneg) ∧
      0 < (growthSlope T Fpos Fneg).im := by
  let A := T+Fpos+Fneg
  let B := Fpos-Fneg
  let C := Fpos+Fneg-T
  let K := Real.sqrt (4*Fpos*Fneg-T^2)
  have hK : K^2=4*Fpos*Fneg-T^2 := Real.sq_sqrt (sub_nonneg.2 hd.le)
  have hA : (A:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hAC : (A:ℂ)*(C:ℂ)=(B:ℂ)^2+(K:ℂ)^2 := by
    rw [←Complex.ofReal_mul,←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_add]
    congr 1
    rw [hK]
    dsimp [A,B,C]
    ring
  have hIm : (growthSlope T Fpos Fneg).im = K/A := by
    change (((B:ℂ)+I*(K:ℂ))/(A:ℂ)).im=K/A
    rw [div_im]
    simp only [add_re,add_im,ofReal_re,ofReal_im,I_re,I_im,mul_re,mul_im,zero_mul,
      mul_zero,one_mul,mul_one,zero_add,add_zero,sub_zero,normSq_ofReal]
    field_simp [show A ≠ 0 from ha.ne']
    <;> ring
  refine ⟨?_,hIm, hIm.symm ▸ div_pos (Real.sqrt_pos.2 (sub_pos.2 hd)) ha⟩
  change (A:ℂ)*(((B:ℂ)+I*(K:ℂ))/(A:ℂ))^2
    -2*(B:ℂ)*(((B:ℂ)+I*(K:ℂ))/(A:ℂ))+(C:ℂ)=0
  apply (mul_right_cancel₀ hA)
  rw [zero_mul]
  let U : ℂ := (B:ℂ)+I*(K:ℂ)
  change ((A:ℂ)*(U/(A:ℂ))^2-2*(B:ℂ)*(U/(A:ℂ))+(C:ℂ))*(A:ℂ)=0
  calc
    _ = U^2 - 2*(B:ℂ)*U+(A:ℂ)*(C:ℂ) := by field_simp [hA] <;> ring
    _ = 0 := by
      rw [hAC]
      dsimp [U]
      linear_combination (K:ℂ)^2 * Complex.I_mul_I

#print axioms common_contact_order_four
#print axioms opposite_null_common_root
end
end SAQG.Foundation.CounterstreamMode
