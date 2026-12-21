import Causal.MovingCut
import Mathlib.Analysis.Calculus.Deriv.Slope
namespace SAQG.Causal.Section12
open Filter Set
open scoped Topology
noncomputable section
theorem refined_stroke_limit (s c V E Z x P : ℝ) (s₀ : 0<s) (c₀ : 0<c) (v₀ : 0<V)
    (e : 0<E) (z : 0<2*E+Z) (x₀ : 0<x) :
    Tendsto (fun y : ℝ=>let D:=s*(y-x);let L:=E+s^2*x*y;let H:=2*E+Z+3*s^2*x*y
      D*L/(2*s*H)*(refinedInterval (16*s*V/(9*c)) (s^2) E Z x y*P)/D^2)
      (𝓝[>] x) (𝓝 ((8*V/(9*c*s*x*x*(E+s^2*x*x)))*P)) := by
  let C:=16*s*V/(9*c)
  let T:=refinedInterval C (s^2) E Z x
  have H : HasDerivAt T (heightRate C (s^2) E Z x) x :=refined_tangent (by positivity) e x₀ x₀
  have J : Tendsto (fun y=>T y/(y-x)) (𝓝[>] x) (𝓝 (heightRate C (s^2) E Z x)) := by
    have A:=H.tendsto_slope.mono_left (nhdsWithin_mono x (show Ioi x⊆{x}ᶜ from fun p h=>ne_of_gt h))
    have S : slope T x=(fun y=>T y/(y-x)) := by
      funext y; rw [slope_def_field,show T x=0 by simp [T,refinedInterval],sub_zero]
    rwa [S] at A
  let K:=fun y : ℝ=>(E+s^2*x*y)*P/(2*s^2*(2*E+Z+3*s^2*x*y))
  have Nh : 0<2*E+Z+3*s^2*x*x := by positivity
  have Lh : 0<E+s^2*x*x := by positivity
  have Kc : ContinuousAt K x := by unfold K;fun_prop (disch:=positivity)
  have A:=((Kc.tendsto.mono_left nhdsWithin_le_nhds).mul J)
  have base : K x*heightRate C (s^2) E Z x=8*V/(9*c*s*x*x*(E+s^2*x*x))*P := by
    have n : 2*E+Z+3*s^2*x^2≠0 := by nlinarith [Nh]
    have l : E+s^2*x^2≠0 := by nlinarith [Lh]
    unfold K C heightRate;rw [show x^2=x*x by ring]
    field_simp [Nh.ne',Lh.ne',n,l,s₀.ne',c₀.ne',x₀.ne'] <;> ring
    all_goals ring_nf at n;field_simp [n] <;> ring
  rw [←base];apply A.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi x) (a:=x)] with y Y
  dsimp only [K,T,C];have N : y-x≠0:=sub_ne_zero.mpr (ne_of_gt Y)
  have H₀ : 0<2*E+Z+3*s^2*x*y := by have n₁ : 0<y:=x₀.trans Y;positivity
  field_simp [N,s₀.ne',H₀.ne'] <;> ring
#print axioms refined_stroke_limit
end
end SAQG.Causal.Section12
