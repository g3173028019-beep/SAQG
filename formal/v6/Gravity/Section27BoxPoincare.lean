import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Exact local Poincaré on a flat interval, the FTC step for the
rectangle/atlas route of the fixed §27 quiet screen. No compact-screen
coercivity or elliptic regularity is used as an assumption. -/
namespace SAQG.Full.Gravity.ProductScreen.LocalPoincare

open Set MeasureTheory intervalIntegral
noncomputable section
set_option autoImplicit false

def lineMean (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in a..b, f t)/(b-a)

theorem interval_integral_real_cauchy {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ)
    (hG : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, g t)^2 ≤ (b-a)*(∫ t in a..b, (g t)^2) := by
  rcases hab.eq_or_lt with rfl|hab
  · simp
  let m := lineMean a b g
  have hG2 : ContinuousOn (fun t=>(g t)^2) (Icc a b) := hG.pow 2
  have h1 := hG.intervalIntegrable_of_Icc (μ:=volume) hab.le
  have h2 := hG2.intervalIntegrable_of_Icc (μ:=volume) hab.le
  have h3 : IntervalIntegrable (fun t => 2*m*g t) volume a b := h1.const_mul _
  have hA : (∫ t in a..b,g t)=(b-a)*m := by
    rw [mul_comm]
    exact ((div_eq_iff (sub_ne_zero.mpr hab.ne')).mp (rfl : m=(∫ t in a..b,g t)/(b-a)))
  have h0 : 0≤∫ t in a..b,(g t-m)^2 :=
    integral_nonneg_of_forall hab.le (fun t=>sq_nonneg (g t-m))
  have hE : (∫ t in a..b,(g t-m)^2)=(∫ t in a..b,(g t)^2)-
      (2*m)*(∫ t in a..b,g t)+(b-a)*m^2 := by
    calc
      (∫ t in a..b,(g t-m)^2)=(∫ t in a..b,(g t)^2-2*m*g t+m^2) := by
        apply intervalIntegral.integral_congr
        intro t _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (h2.sub h3) intervalIntegrable_const,
          intervalIntegral.integral_sub h2 h3, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const,smul_eq_mul]
  rw [hE,hA] at h0
  have hm : (b-a)*m^2≤∫ t in a..b,(g t)^2 := by linarith only [h0]
  rw [hA]
  calc
    ((b-a)*m)^2=(b-a)*((b-a)*m^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hab.le)

theorem actual_interval_pair_from_derivative
    {a b x y : ℝ} (hab : a≤b) (hx : x∈Icc a b) (hy : y∈Icc a b)
    (f g : ℝ → ℝ) (hg : ContinuousOn g (Icc a b))
    (hD : ∀ z∈Icc a b, HasDerivAt f (g z) z) :
    (f x-f y)^2≤(b-a)*(∫ t in a..b,(g t)^2) := by
  have hI := (hg.pow 2).intervalIntegrable_of_Icc (μ:=volume) hab
  have hN : ∀ c d : ℝ, c∈Icc a b → d∈Icc a b → c≤d →
      (f d-f c)^2≤(b-a)*(∫ t in a..b,(g t)^2) := by
    intro c d hc hd hcd
    have hS : Icc c d ⊆ Icc a b := Icc_subset_Icc hc.1 hd.2
    have h_gc := hg.mono hS
    have hFtc : (∫ t in c..d,g t)=f d-f c := by
      apply integral_eq_sub_of_hasDerivAt
      · rw [uIcc_of_le hcd]
        exact fun t ht=>hD t (hS ht)
      · exact h_gc.intervalIntegrable_of_Icc (μ:=volume) hcd
    rw [←hFtc]
    have hL : d-c≤b-a := by linarith only [hc.1,hd.2]
    have hMp := integral_mono_interval hc.1 hcd hd.2
      (ae_of_all _ fun t=>sq_nonneg (g t)) hI
    have h0 : 0≤∫ t in c..d,(g t)^2 :=
      integral_nonneg_of_forall hcd (fun t=>sq_nonneg (g t))
    exact (interval_integral_real_cauchy hcd g h_gc).trans
      (mul_le_mul hL hMp h0 (sub_nonneg.mpr hab))
  rcases le_total y x with h|h
  · exact hN y x hy hx h
  · calc
      (f x-f y)^2=(f y-f x)^2 := by ring
      _ ≤ _ := hN x y hx hy h

theorem actual_interval_poincare
    {a b : ℝ} (hab : a<b) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hD : ∀ z∈Icc a b, HasDerivAt f (g z) z) :
    (∫ x in a..b,(f x-lineMean a b f)^2)≤(b-a)^2*(∫ t in a..b,(g t)^2) := by
  let C := (b-a)*(∫ t in a..b,(g t)^2)
  let m := lineMean a b f
  have hL : 0<b-a := sub_pos.mpr hab
  have hbound : ∀ x∈Icc a b, (f x-m)^2≤C := by
    intro x hx
    let d (y : ℝ) := f x-f y
    have hd : ContinuousOn d (Icc a b) := continuousOn_const.sub hf
    have hD' : (∫ t in a..b,d t)=(b-a)*(f x-m) := by
      unfold d
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hf.intervalIntegrable_of_Icc (μ:=volume) hab.le),
        intervalIntegral.integral_const,smul_eq_mul,mul_sub,mul_comm (b-a) m]
      unfold m lineMean
      rw [div_mul_cancel₀ _ hL.ne']
    have hCs := interval_integral_real_cauchy hab.le d hd
    rw [hD'] at hCs
    have hpair : (∫ t in a..b,(d t)^2)≤(b-a)*C := by
      rw [←smul_eq_mul,←intervalIntegral.integral_const]
      exact integral_mono_on hab.le ((hd.pow 2).intervalIntegrable_of_Icc (μ:=volume) hab.le)
        intervalIntegrable_const (fun y hy => actual_interval_pair_from_derivative hab.le hx hy f g hg hD)
    have H := hCs.trans (mul_le_mul_of_nonneg_left hpair hL.le)
    have H' : (b-a)^2*(f x-m)^2≤(b-a)^2*C := by
      nlinarith only [H]
    exact le_of_mul_le_mul_left H' (sq_pos_of_pos hL)
  have hI : IntervalIntegrable (fun x=>(f x-m)^2) volume a b :=
    ((hf.sub continuousOn_const).pow 2).intervalIntegrable_of_Icc (μ:=volume) hab.le
  calc
    (∫ x in a..b,(f x-m)^2) ≤ ∫ _ in a..b,C :=
      integral_mono_on hab.le hI intervalIntegrable_const hbound
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; dsimp [C]; ring

#print axioms interval_integral_real_cauchy
#print axioms actual_interval_pair_from_derivative
#print axioms actual_interval_poincare
end
end SAQG.Full.Gravity.ProductScreen.LocalPoincare
