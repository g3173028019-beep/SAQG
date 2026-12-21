import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! The finite two-gap identity behind the literal §17 derivative
−∫ λ(G′)². Both branches, including equal masses, use actual primitives. -/
namespace SAQG.Full.Dynamics
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1100000

private theorem integral_of_pos_primitive {f g : ℝ→ℝ} {L : ℝ}
    (hd : ∀ x≥0, HasDerivAt f (g x) x) (hp : ∀ x>0, 0≤g x)
    (hL : Tendsto f atTop (𝓝 L)) :
    ∫ x in Ioi (0:ℝ),g x = L-f 0 := by
  have hi := integrableOn_Ioi_deriv_of_nonneg ((hd 0 le_rfl).continuousAt.continuousWithinAt)
    (fun x hx => hd x (mem_Ioi.mp hx).le) (fun x hx => hp x (mem_Ioi.mp hx)) hL
  exact integral_Ioi_of_hasDerivAt_of_tendsto' (fun x hx => hd x hx) hi hL

private theorem integral_on_unit_primitive {f g : ℝ→ℝ}
    (hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (g x) x)
    (hc : ContinuousOn g (Icc (0:ℝ) 1)) :
    ∫ x in (0:ℝ)..1,g x = f 1-f 0 := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
    (hc.intervalIntegrable_of_Icc zero_le_one)

private theorem equal_radial (a : ℝ) (ha : 0<a) :
    (∫ x in Ioi (0:ℝ),x/((x+a)^2*(x+a)^2))=1/(6*a^2) := by
  let f := fun x : ℝ => -(1/(2*(x+a)^2))+a/(3*(x+a)^3)
  have hd (x : ℝ) (hx : 0≤x) :
      HasDerivAt f (x/((x+a)^2*(x+a)^2)) x := by
    have hpos : 0<x+a := by linarith
    have h := (hasDerivAt_id x).add_const a
    have h2 : (2*(x+a)^2) ≠ 0 := by positivity
    have h3 : (3*(x+a)^3) ≠ 0 := by positivity
    have hr := (((h.pow 2).const_mul 2).inv h2).neg.add
      (((h.pow 3).const_mul 3).inv h3 |>.const_mul a)
    convert hr using 1
    · funext t
      simp [f,Pi.pow_apply,Pi.neg_apply,Pi.add_apply,div_eq_mul_inv]
    · norm_num [Pi.pow_apply]
      field_simp [hpos.ne'] <;> ring
  have ht : Tendsto (fun x : ℝ=>x+a) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have ht₂ := (tendsto_pow_atTop (α:=ℝ) (n:=2) (by decide)).comp ht
  have ht₃ := (tendsto_pow_atTop (α:=ℝ) (n:=3) (by decide)).comp ht
  have hlim : Tendsto f atTop (𝓝 0) := by
    have hh := (((ht₂.const_mul_atTop (by norm_num : (0:ℝ)<2)).const_div_atTop 1).neg).add
      ((ht₃.const_mul_atTop (by norm_num : (0:ℝ)<3)).const_div_atTop a)
    simpa [f,Function.comp_apply] using hh
  have h := integral_of_pos_primitive hd (fun x hx => by positivity) hlim
  rw [h]
  unfold f
  field_simp [ha.ne']
  <;> ring

private theorem unequal_radial (a b : ℝ) (ha : 0<a) (hb : 0<b) (hne : a≠b) :
    (∫ x in Ioi (0:ℝ),x/((x+a)^2*(x+b)^2)) =
      (a+b)*Real.log (a/b)/(a-b)^3-2/(a-b)^2 := by
  let A := (a+b)/(b-a)^3
  let f := fun x : ℝ =>
    A*Real.log ((x+a)/(x+b))+a/((b-a)^2*(x+a))+b/((b-a)^2*(x+b))
  have hn : b-a≠0 := sub_ne_zero.mpr hne.symm
  have hd (x : ℝ) (hx : 0≤x) : HasDerivAt f (x/((x+a)^2*(x+b)^2)) x := by
    have ha' : 0<x+a := by linarith
    have hb' : 0<x+b := by linarith
    have hA := (hasDerivAt_id x).add_const a
    have hB := (hasDerivAt_id x).add_const b
    have hQ := hA.div hB hb'.ne'
    have hlog := ((Real.hasDerivAt_log (div_pos ha' hb').ne').comp x hQ).const_mul A
    have h1 := ((hA.const_mul ((b-a)^2)).inv (mul_ne_zero (pow_ne_zero _ hn) ha'.ne')).const_mul a
    have h2 := ((hB.const_mul ((b-a)^2)).inv (mul_ne_zero (pow_ne_zero _ hn) hb'.ne')).const_mul b
    have H := (hlog.add h1).add h2
    convert H using 1
    · funext t
      simp [f,Function.comp_apply,Pi.add_apply,div_eq_mul_inv]
    · norm_num [Pi.pow_apply,id_eq]
      unfold A
      field_simp [ha'.ne',hb'.ne',hn] <;> ring
  have hxA : Tendsto (fun x : ℝ=>x+a) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have hxB : Tendsto (fun x : ℝ=>x+b) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have hq : Tendsto (fun x : ℝ => (x+a)/(x+b)) atTop (𝓝 1) := by
    have h := (hxB.const_div_atTop (a-b)).const_add 1
    refine (by simpa only [add_zero] using h : Tendsto (fun x : ℝ => 1+(a-b)/(x+b)) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    have hp : 0<x+b := by linarith
    field_simp [hp.ne']
    <;> ring
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
  have hlim : Tendsto f atTop (𝓝 0) := by
    have hC : 0<(b-a)^2 := sq_pos_of_ne_zero hn
    have h := ((hlog.const_mul A).add
      ((hxA.const_mul_atTop hC).const_div_atTop a)).add
      ((hxB.const_mul_atTop hC).const_div_atTop b)
    simpa only [f,Function.comp_apply,Real.log_one,mul_zero,zero_add] using h
  have h := integral_of_pos_primitive hd (fun x hx => by positivity) hlim
  rw [h]
  unfold f A
  simp only [zero_add]
  have e : b-a=-(a-b) := by ring
  rw [e]
  field_simp [ha.ne',hb.ne',sub_ne_zero.mpr hne]
  <;> ring

theorem two_gap_radial_squared_equals_feynman_slope (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (∫ x in Ioi (0:ℝ),x/((x+a)^2*(x+b)^2)) =
      ∫ t in (0:ℝ)..1,t*(1-t)/(b+(a-b)*t)^2 := by
  by_cases heq : a=b
  · subst b
    simp only [sub_self,zero_mul,add_zero]
    rw [equal_radial a ha]
    let F := fun t : ℝ => (t^2/2-t^3/3)/a^2
    have hD (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) : HasDerivAt F (x*(1-x)/a^2) x := by
      have h := hasDerivAt_id x
      have H := (((h.pow 2).div_const 2).sub ((h.pow 3).div_const 3)).div_const (a^2)
      convert H using 1
      · funext t
        simp [F,Pi.sub_apply,Pi.pow_apply]
      · norm_num [Pi.pow_apply] <;> ring
    have hc : ContinuousOn (fun t : ℝ => t*(1-t)/a^2) (Icc 0 1) := (by fun_prop : Continuous _).continuousOn
    rw [integral_on_unit_primitive hD hc]
    unfold F
    ring
  · rw [unequal_radial a b ha hb heq]
    let d := a-b
    let q := fun t : ℝ => b+d*t
    let F := fun t : ℝ => ((a+b)*Real.log (q t)-q t+a*b/q t)/d^3
    have hq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0<q t := by
      rcases eq_or_lt_of_le ht.2 with rfl|h
      · unfold q d
        simpa using ha
      · have e : q t = t*a+(1-t)*b := by unfold q d; ring
        rw [e]
        exact add_pos_of_nonneg_of_pos (mul_nonneg ht.1 ha.le) (mul_pos (sub_pos.mpr h) hb)
    have H (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        HasDerivAt F (t*(1-t)/(q t)^2) t := by
      have h1 : HasDerivAt q d t := by simpa [q] using ((hasDerivAt_id t).const_mul d).const_add b
      have hl := ((Real.hasDerivAt_log (hq t ht).ne').comp t h1).const_mul (a+b)
      have hi := (h1.inv (hq t ht).ne').const_mul (a*b)
      have H := ((hl.sub h1).add hi).div_const (d^3)
      convert H using 1
      · ext t; simp [F,Function.comp_apply,div_eq_mul_inv]
      · have hq' := (hq t ht).ne'
        field_simp [hq', show d≠0 from sub_ne_zero.mpr heq]
        unfold q d
        ring
    have hC : ContinuousOn (fun t : ℝ => t*(1-t)/(q t)^2) (Icc 0 1) := by
      have hN : Continuous (fun t : ℝ => t*(1-t)) := by fun_prop
      have hD : Continuous (fun t : ℝ => (q t)^2) := by unfold q; fun_prop
      exact hN.continuousOn.div hD.continuousOn (fun t ht => pow_ne_zero _ (hq t ht).ne')
    change _=∫ t in (0:ℝ)..1,t*(1-t)/(q t)^2
    rw [integral_on_unit_primitive H hC]
    have e0 : q 0=b := by simp [q]
    have e1 : q 1=a := by unfold q d; ring
    unfold F d
    rw [e0,e1,Real.log_div ha.ne' hb.ne']
    field_simp [ha.ne',hb.ne',sub_ne_zero.mpr heq]
    <;> ring

#print axioms two_gap_radial_squared_equals_feynman_slope
end
end SAQG.Full.Dynamics
