import Causal.Refinement
/-! Divergence of the *formal clock*, not extension of the nondegenerate
simplicial branch to p=0. -/
namespace SAQG.Causal.Section12
open MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section
theorem clock_zero_lower (C a E Z p : ℝ) (c : 0<C) (a₀ : 0<a) (e : 0<E) (z : 0<2*E+Z)
    (x : 0<p) (y : p≤1) :
    (C*(2*E+Z)/(E+a)^2)*(1/p-1)≤refinedInterval C a E Z p 1 := by
  let k:=C*(2*E+Z)/(E+a)^2
  have D (t : ℝ) (h : t∈[[p,1]]) : 0<t := by rw [uIcc_of_le y] at h;exact x.trans_le h.1
  have N (t : ℝ) (h : t∈[[p,1]]) : HasDerivAt (fun s : ℝ=> -k/s) (k/t^2) t := by
    have v:=((hasDerivAt_id t).inv (D t h).ne').const_mul (-k)
    simpa [div_eq_mul_inv] using v
  have J : IntervalIntegrable (fun t : ℝ=>k/t^2) volume p 1 := by
    apply ContinuousOn.intervalIntegrable;apply continuousOn_const.div (continuous_pow 2).continuousOn
    exact fun t h=>pow_ne_zero _ (D t h).ne'
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt N J
  have A:=intervalIntegral.integral_mono_on y J (rate_integrable (C:=C) (Z:=Z) a₀ e x zero_lt_one)
    (fun t (h:t∈Icc p 1)=>show k/t^2≤heightRate C a E Z t from by
      have T : 0<t:=x.trans_le h.1
      have s₁ : t^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0≤1+t by positivity)]
      have s₂ : E+a*t^2≤E+a := by nlinarith [mul_le_mul_of_nonneg_left s₁ a₀.le]
      have S : (E+a*t^2)^2≤(E+a)^2:=pow_le_pow_left₀ (by positivity) s₂ 2
      unfold k heightRate
      rw [div_div,show (E+a)^2*t^2=t^2*(E+a)^2 by ring]
      apply div_le_div₀ (by positivity) _ (by positivity) (mul_le_mul_of_nonneg_left S (sq_nonneg t))
      nlinarith only [mul_nonneg c.le (mul_nonneg (show 0≤3*a by positivity) (sq_nonneg t))])
  rw [I] at A;change k*(1/p-1)≤_
  convert A using 1 <;> first | rfl | ring

theorem clock_diverges_at_zero (C a E Z : ℝ) (c : 0<C) (a₀ : 0<a) (e : 0<E) (z : 0<2*E+Z) :
    Tendsto (fun p=>refinedInterval C a E Z p 1) (𝓝[>] 0) atTop := by
  let k:=C*(2*E+Z)/(E+a)^2
  have K : 0<k := by dsimp [k];positivity
  apply tendsto_atTop.2;intro M
  have A:=self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)
  have B : ∀ᶠ p : ℝ in 𝓝[>] 0,p<min 1 (k/(|M|+k+1)) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min zero_lt_one (div_pos K (by positivity))))
  filter_upwards [A,B] with p p₀ L
  have P : 0<p:=p₀
  have v:=(lt_min_iff.mp L)
  have G:=clock_zero_lower C a E Z p c a₀ e z P v.1.le
  apply le_trans _ G
  change M≤k*(1/p-1)
  have G' := (lt_div_iff₀ (show 0 < |M|+k+1 by positivity)).mp v.2
  rw [show k*(1/p-1)=k/p-k by ring,le_sub_iff_add_le,le_div_iff₀ P]
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self M) P.le]
#print axioms clock_zero_lower
#print axioms clock_diverges_at_zero
end
end SAQG.Causal.Section12
