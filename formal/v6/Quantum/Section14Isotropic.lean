import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The isotropic spoke factor in lines 4136–4142. The real
probability law is supported on the unit sphere. Only the
specified consequences of isotropy are used; the actual
fixed-axis triplet coefficient is checked separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
open Set Filter MeasureTheory
namespace SAQG.Quantum

abbrev Section14Direction := ℝ × ℝ × ℝ

noncomputable def section14SpokeMonomial (a b c : ℕ) (p : Section14Direction) : ℝ :=
  p.1^a*p.2.1^b*p.2.2^c

noncomputable def section14RotateQuarter (p : Section14Direction) : Section14Direction :=
  ((p.1+p.2.1)/Real.sqrt 2,(-p.1+p.2.1)/Real.sqrt 2,p.2.2)

structure Section14IsotropicSpokes (μ : Measure Section14Direction) : Prop where
  onUnit : ∀ᵐ p ∂μ, p.1^2+p.2.1^2+p.2.2^2=1
  swapXY : Measure.map (fun p : Section14Direction => (p.2.1,p.1,p.2.2)) μ=μ
  swapYZ : Measure.map (fun p : Section14Direction => (p.1,p.2.2,p.2.1)) μ=μ
  flipX : Measure.map (fun p : Section14Direction => (-p.1,p.2.1,p.2.2)) μ=μ
  rotate : Measure.map section14RotateQuarter μ=μ

private theorem section14SpokeMonomial_integrable (μ : Measure Section14Direction) [IsProbabilityMeasure μ]
    (h : Section14IsotropicSpokes μ) (a b c : ℕ) :
    Integrable (section14SpokeMonomial a b c) μ := by
  refine (integrable_const (1:ℝ)).mono' (by unfold section14SpokeMonomial; fun_prop) ?_
  filter_upwards [h.onUnit] with p hp
  have ha : |p.1| ≤ 1 := by
    have hs : p.1^2 ≤ (1:ℝ)^2 := by nlinarith only [hp,sq_nonneg p.2.1,sq_nonneg p.2.2]
    simpa only [abs_one] using (sq_le_sq.mp hs)
  have hb : |p.2.1| ≤ 1 := by
    have hs : p.2.1^2 ≤ (1:ℝ)^2 := by nlinarith only [hp,sq_nonneg p.1,sq_nonneg p.2.2]
    simpa only [abs_one] using (sq_le_sq.mp hs)
  have hc : |p.2.2| ≤ 1 := by
    have hs : p.2.2^2 ≤ (1:ℝ)^2 := by nlinarith only [hp,sq_nonneg p.1,sq_nonneg p.2.1]
    simpa only [abs_one] using (sq_le_sq.mp hs)
  simp only [section14SpokeMonomial,Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_one₀ (mul_le_one₀ (pow_le_one₀ (abs_nonneg _) ha) (by positivity)
      (pow_le_one₀ (abs_nonneg _) hb)) (by positivity) (pow_le_one₀ (abs_nonneg _) hc)

theorem section14Isotropic_shearWeight (μ : Measure Section14Direction) [IsProbabilityMeasure μ]
    (h : Section14IsotropicSpokes μ) :
    (∫ p, p.1^2*p.2.1^2 ∂μ) = 1/15 := by
  let m (a b c : ℕ) := ∫ p, section14SpokeMonomial a b c p ∂μ
  have hInt (a b c : ℕ) := section14SpokeMonomial_integrable μ h a b c
  have hMap (g : Section14Direction → Section14Direction) (hm : Measurable g)
      (hInv : Measure.map g μ = μ) (a b c : ℕ) :
      (∫ p, section14SpokeMonomial a b c (g p) ∂μ) = m a b c := by
    rw [← integral_map hm.aemeasurable (by unfold section14SpokeMonomial; fun_prop),hInv]
  have hXY (a b c : ℕ) : m a b c = m b a c := by
    have hh := hMap _ (by fun_prop) h.swapXY a b c
    rw [← hh]
    apply integral_congr_ae
    exact Eventually.of_forall (fun p => by unfold section14SpokeMonomial; ring)
  have hYZ (a b c : ℕ) : m a b c = m a c b := by
    have hh := hMap _ (by fun_prop) h.swapYZ a b c
    rw [← hh]
    apply integral_congr_ae
    exact Eventually.of_forall (fun p => by unfold section14SpokeMonomial; ring)
  have hOdd31 : m 3 1 0 = 0 := by
    have hh := hMap _ (by fun_prop) h.flipX 3 1 0
    have hh' : (∫ p, section14SpokeMonomial 3 1 0 (-p.1,p.2.1,p.2.2) ∂μ) = -m 3 1 0 := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact Eventually.of_forall (fun p => by unfold section14SpokeMonomial; ring)
    rw [hh'] at hh
    linarith only [hh]
  have hOdd13 : m 1 3 0 = 0 := (hXY 1 3 0).trans hOdd31
  let f (p : Section14Direction) :=
    (section14SpokeMonomial 4 0 0 p+4*section14SpokeMonomial 3 1 0 p+
      6*section14SpokeMonomial 2 2 0 p+4*section14SpokeMonomial 1 3 0 p+
      section14SpokeMonomial 0 4 0 p)/4
  have hf (p : Section14Direction) : section14SpokeMonomial 4 0 0 (section14RotateQuarter p) = f p := by
    have h0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have h4 : (Real.sqrt 2)^4=4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by norm_num)]; norm_num
    unfold section14RotateQuarter f section14SpokeMonomial
    simp only [pow_zero,mul_one,div_pow,h4]
    ring
  have hR := hMap section14RotateQuarter (by unfold section14RotateQuarter; fun_prop) h.rotate 4 0 0
  have hIntF :
      (∫ p, f p ∂μ) = (m 4 0 0+4*m 3 1 0+6*m 2 2 0+4*m 1 3 0+m 0 4 0)/4 := by
    unfold f
    rw [integral_div]
    have h₁ := hInt 4 0 0
    have h₂ := (hInt 3 1 0).const_mul 4
    have h₃ := (hInt 2 2 0).const_mul 6
    have h₄ := (hInt 1 3 0).const_mul 4
    have e₅ := integral_add (((h₁.add h₂).add h₃).add h₄) (hInt 0 4 0)
    have e₄ := integral_add ((h₁.add h₂).add h₃) h₄
    have e₃ := integral_add (h₁.add h₂) h₃
    have e₂ := integral_add h₁ h₂
    simp only [Pi.add_apply] at e₅ e₄ e₃ e₂
    rw [e₅,e₄,e₃,e₂]
    simp only [integral_const_mul,m]
  simp_rw [hf] at hR
  rw [hIntF,hOdd31,hOdd13,← hXY 4 0 0] at hR
  let F (p : Section14Direction) :=
    section14SpokeMonomial 4 0 0 p+section14SpokeMonomial 0 4 0 p+
    section14SpokeMonomial 0 0 4 p+2*section14SpokeMonomial 2 2 0 p+
    2*section14SpokeMonomial 2 0 2 p+2*section14SpokeMonomial 0 2 2 p
  have hOne : (∫ p, F p ∂μ) = 1 := by
    rw [← show (∫ _ : Section14Direction, (1:ℝ) ∂μ)=1 by simp]
    apply integral_congr_ae
    filter_upwards [h.onUnit] with p hp
    have HH : F p=(p.1^2+p.2.1^2+p.2.2^2)^2 := by
      unfold F section14SpokeMonomial
      ring
    norm_num [HH,hp]
  have hF :
      (∫ p, F p ∂μ)=m 4 0 0+m 0 4 0+m 0 0 4+2*m 2 2 0+2*m 2 0 2+2*m 0 2 2 := by
    unfold F
    have h₁ := hInt 4 0 0
    have h₂ := hInt 0 4 0
    have h₃ := hInt 0 0 4
    have h₄ := (hInt 2 2 0).const_mul 2
    have h₅ := (hInt 2 0 2).const_mul 2
    have h₆ := (hInt 0 2 2).const_mul 2
    have e₆ := integral_add ((((h₁.add h₂).add h₃).add h₄).add h₅) h₆
    have e₅ := integral_add (((h₁.add h₂).add h₃).add h₄) h₅
    have e₄ := integral_add ((h₁.add h₂).add h₃) h₄
    have e₃ := integral_add (h₁.add h₂) h₃
    have e₂ := integral_add h₁ h₂
    simp only [Pi.add_apply] at e₆ e₅ e₄ e₃ e₂
    rw [e₆,e₅,e₄,e₃,e₂]
    simp only [integral_const_mul,m]
  rw [hF,← hYZ 0 4 0,← hXY 4 0 0,← hXY 2 0 2,← hYZ 2 2 0] at hOne
  have hEnd : m 2 2 0 = 1/15 := by linarith only [hR,hOne]
  simpa only [m,section14SpokeMonomial,pow_zero,mul_one] using hEnd

#print axioms section14Isotropic_shearWeight
end SAQG.Quantum
