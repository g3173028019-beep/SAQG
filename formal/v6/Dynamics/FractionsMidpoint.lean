import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! §19, main.tex 5834–5850. The original midpoint constant 1/12
is obtained by integrating the exact reciprocal residual on each
physical spin bin. Both inequalities have the same true reciprocal. -/
namespace SAQG.Full.Dynamics.Fractions
open Set MeasureTheory
open scoped Interval BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def midpointFraction (d r : ℕ) : ℝ := ((r:ℝ)+1/2)/(d:ℝ)

def midpointAverage (d : ℕ) (f : ℝ→ℝ) : ℝ :=
  (∑ r ∈ Finset.range d,f (midpointFraction d r))/(d:ℝ)

def reciprocalLoad (c a s : ℝ) : ℝ := (c+a*s)⁻¹

theorem reciprocal_midpoint_exact_residual
    (c a m s : ℝ) (hm : c+a*m≠0) (hs : c+a*s≠0) :
    reciprocalLoad c a s-reciprocalLoad c a m+
      (a/(c+a*m)^2)*(s-m) =
      a^2*(s-m)^2/((c+a*m)^2*(c+a*s)) := by
  unfold reciprocalLoad
  field_simp [hm,hs]
  ring

private theorem midpoint_linear_integral (l u : ℝ) :
    (∫ s in l..u,s-(l+u)/2)=0 := by
  have hi : IntervalIntegrable (fun x : ℝ => x) volume l u := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi (continuous_const.intervalIntegrable _ _),
    integral_id,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

private theorem midpoint_square_integral (l u : ℝ) :
    (∫ s in l..u,(s-(l+u)/2)^2)=(u-l)^3/12 := by
  let m := (l+u)/2
  have E : (fun s : ℝ => (s-m)^2)=(fun s => (s^2+(-2*m)*s)+m^2) := by
    funext s; ring
  change (∫ s in l..u,(s-m)^2)=_
  rw [E]
  have hi : IntervalIntegrable (fun s : ℝ => s^2+(-2*m)*s) volume l u :=
    ((continuous_id.pow 2).add (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun s : ℝ => (-2*m)*s) volume l u :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hk : IntervalIntegrable (fun x : ℝ => x^2) volume l u := (continuous_id.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_add hk hj,
    intervalIntegral.integral_const_mul,integral_pow,integral_id,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  dsimp only [m]
  ring

private theorem reciprocal_integrable_of_bounds (c a l u w : ℝ)
    (hlu : l≤u) (hw : 0<w) (hb : ∀ s∈Icc l u,w≤c+a*s) :
    IntervalIntegrable (reciprocalLoad c a) volume l u := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hlu]
  unfold reciprocalLoad
  exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn).inv₀
    (fun s hs => (hw.trans_le (hb s hs)).ne')

theorem reciprocal_midpoint_cell_bounds
    (c a l u w U : ℝ) (hlu : l≤u) (hw : 0<w)
    (hb : ∀ s∈Icc l u,w≤c+a*s ∧ c+a*s≤U) :
    let m := (l+u)/2
    let e := (∫ s in l..u,reciprocalLoad c a s)-(u-l)*reciprocalLoad c a m
    a^2*(u-l)^3/(12*U^3)≤e ∧ e≤a^2*(u-l)^3/(12*w^3) := by
  intro m e
  let f := reciprocalLoad c a
  let z := fun s : ℝ => c+a*s
  let r := fun s : ℝ => f s-f m+(a/(z m)^2)*(s-m)
  let lo := fun s : ℝ => (a^2/U^3)*(s-m)^2
  let hi := fun s : ℝ => (a^2/w^3)*(s-m)^2
  have hm : m∈Icc l u := ⟨by dsimp only [m]; linarith,by dsimp only [m]; linarith⟩
  have hzm : 0<z m := hw.trans_le (hb m hm).1
  have hU : 0<U := hzm.trans_le (hb m hm).2
  have hf : IntervalIntegrable f volume l u := reciprocal_integrable_of_bounds c a l u w hlu hw (fun s hs => (hb s hs).1)
  have hlin : IntervalIntegrable (fun s : ℝ => (a/(z m)^2)*(s-m)) volume l u :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hr : IntervalIntegrable r volume l u := (hf.sub (continuous_const.intervalIntegrable _ _)).add hlin
  have hlo : IntervalIntegrable lo volume l u :=
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable _ _
  have hhi : IntervalIntegrable hi volume l u :=
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable _ _
  have hpoint (s : ℝ) (hs : s∈Icc l u) : lo s≤r s ∧ r s≤hi s := by
    have hz : 0<z s := hw.trans_le (hb s hs).1
    have hmB : w≤z m ∧ z m≤U := hb m hm
    have hsB : w≤z s ∧ z s≤U := hb s hs
    have hdenL : w^3≤(z m)^2*z s := by
      rw [pow_succ w 2]
      exact mul_le_mul (pow_le_pow_left₀ hw.le hmB.1 2) hsB.1 hw.le (sq_nonneg _)
    have hdenU : (z m)^2*z s≤U^3 := by
      rw [pow_succ U 2]
      exact mul_le_mul (pow_le_pow_left₀ hzm.le hmB.2 2) hsB.2 hz.le (sq_nonneg _)
    have hnum : 0≤a^2*(s-m)^2 := by positivity
    have hrd : r s=a^2*(s-m)^2/((z m)^2*z s) :=
      reciprocal_midpoint_exact_residual c a m s hzm.ne' hz.ne'
    rw [hrd]
    constructor
    · have hq := div_le_div_of_nonneg_left hnum (by positivity : 0<(z m)^2*z s) hdenU
      simpa [lo,div_mul_eq_mul_div, mul_comm (U^3) ((s-m)^2)] using hq
    · have hq := div_le_div_of_nonneg_left hnum (pow_pos hw 3) hdenL
      simpa [hi,div_mul_eq_mul_div,mul_comm (w^3) ((s-m)^2)] using hq
  have hE : (∫ s in l..u,r s)=e := by
    unfold r e
    rw [intervalIntegral.integral_add (hf.sub (continuous_const.intervalIntegrable _ _)) hlin,
      intervalIntegral.integral_sub hf (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      midpoint_linear_integral l u]
    simp [f]
  have hL : (∫ s in l..u,lo s)=a^2*(u-l)^3/(12*U^3) := by
    unfold lo
    rw [intervalIntegral.integral_const_mul,midpoint_square_integral l u]
    ring
  have hH : (∫ s in l..u,hi s)=a^2*(u-l)^3/(12*w^3) := by
    unfold hi
    rw [intervalIntegral.integral_const_mul,midpoint_square_integral l u]
    ring
  rw [←hE,←hL,←hH]
  exact ⟨intervalIntegral.integral_mono_on hlu hlo hr (fun s hs => (hpoint s hs).1),
    intervalIntegral.integral_mono_on hlu hr hhi (fun s hs => (hpoint s hs).2)⟩

theorem reciprocal_midpoint_bounds
    (d : ℕ) (hd : 0<d) (c a w U : ℝ) (hw : 0<w)
    (hb : ∀ s∈Icc (0:ℝ) 1,w≤c+a*s ∧ c+a*s≤U) :
    a^2/(12*(d:ℝ)^2*U^3) ≤
      (∫ s in (0:ℝ)..1,reciprocalLoad c a s)-midpointAverage d (reciprocalLoad c a) ∧
    (∫ s in (0:ℝ)..1,reciprocalLoad c a s)-midpointAverage d (reciprocalLoad c a)
      ≤ a^2/(12*(d:ℝ)^2*w^3) := by
  let f := reciprocalLoad c a
  let x := fun n : ℕ => (n:ℝ)/(d:ℝ)
  let err := fun n : ℕ => (∫ s in x n..x (n+1), f s)-((d:ℝ)⁻¹)*f (midpointFraction d n)
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have hU : 0<U := hw.trans_le ((hb 0 (by norm_num)).1.trans (hb 0 (by norm_num)).2)
  have hOrd (n : ℕ) : x n≤x (n+1) := by
    unfold x
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hdR.le
  have hInside (n : ℕ) (hn : n<d) : Icc (x n) (x (n+1))⊆Icc (0:ℝ) 1 := by
    intro s hs
    have hu : x (n+1)≤1 := by unfold x; apply (div_le_one₀ hdR).2; exact_mod_cast hn
    exact ⟨(by unfold x; positivity : 0≤x n).trans hs.1,hs.2.trans hu⟩
  have hCell (n : ℕ) (hn : n∈Finset.range d) :
      a^2*((d:ℝ)⁻¹)^3/(12*U^3)≤err n ∧ err n≤a^2*((d:ℝ)⁻¹)^3/(12*w^3) := by
    have H := reciprocal_midpoint_cell_bounds c a (x n) (x (n+1)) w U (hOrd n) hw
      (fun s hs => hb s (hInside n (Finset.mem_range.mp hn) hs))
    dsimp only at H
    have hwidth : x (n+1)-x n=(d:ℝ)⁻¹ := by unfold x; push_cast; ring
    have hmid : (x n+x (n+1))/2=midpointFraction d n := by
      unfold x midpointFraction
      push_cast
      ring
    rw [hwidth,hmid] at H
    exact H
  have hSplit : (∑ n∈Finset.range d,∫ s in x n..x (n+1),f s)=(∫ s in (0:ℝ)..1,f s) := by
    have H := intervalIntegral.sum_integral_adjacent_intervals (a:=x) (n:=d)
      (fun n hn => reciprocal_integrable_of_bounds c a (x n) (x (n+1)) w (hOrd n) hw
        (fun s hs => (hb s (hInside n hn hs)).1))
    have h0 : x 0=0 := by simp [x]
    have h1 : x d=1 := div_self hdR.ne'
    rw [h0,h1] at H
    exact H
  have hErr : (∫ s in (0:ℝ)..1,f s)-midpointAverage d f=∑ n∈Finset.range d,err n := by
    unfold err midpointAverage
    rw [Finset.sum_sub_distrib,hSplit,←Finset.mul_sum]
    ring
  have hlo := Finset.sum_le_sum (fun n hn => (hCell n hn).1)
  have hhi := Finset.sum_le_sum (fun n hn => (hCell n hn).2)
  rw [show (∑ _ ∈ Finset.range d,a^2*((d:ℝ)⁻¹)^3/(12*U^3))=a^2/(12*(d:ℝ)^2*U^3) by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp [hdR.ne',hU.ne'] ] at hlo
  rw [show (∑ _ ∈ Finset.range d,a^2*((d:ℝ)⁻¹)^3/(12*w^3))=a^2/(12*(d:ℝ)^2*w^3) by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp [hdR.ne',hw.ne'] ] at hhi
  change _≤(∫ s in (0:ℝ)..1,f s)-midpointAverage d f ∧
    (∫ s in (0:ℝ)..1,f s)-midpointAverage d f≤_
  rw [hErr]
  exact ⟨hlo,hhi⟩

#print axioms reciprocal_midpoint_exact_residual
#print axioms reciprocal_midpoint_cell_bounds
#print axioms reciprocal_midpoint_bounds
end
end SAQG.Full.Dynamics.Fractions
