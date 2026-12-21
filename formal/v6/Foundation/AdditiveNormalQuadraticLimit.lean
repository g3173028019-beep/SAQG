import Foundation.AdditiveNormalEllipticity
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The verified additive stress is the actual coefficient at second
order in the physical normal displacement amplitude, and its strict
positivity gives positive eigenvalues for the real symmetric symbol. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
open Filter Set
open scoped Topology
namespace SAQG.Foundation

abbrev AdditiveAmbientSpace := ℝ × ℝ × ℝ

/-- The actual affine normal embedding
`(t,s) ↦ (t,s,ε(r.u*t+r.v*s))` into the flat ambient Lorentz chart. -/
noncomputable def additiveActualNormalEmbed (ε : ℝ) (r : PlaneVector ℝ) :
    (ℝ × ℝ) →L[ℝ] AdditiveAmbientSpace :=
  let t := ContinuousLinearMap.fst ℝ ℝ ℝ
  let s := ContinuousLinearMap.snd ℝ ℝ ℝ
  t.prod (s.prod (ε • (r.u • t+r.v • s)))

noncomputable def additiveAmbientMetric (p q : AdditiveAmbientSpace) : ℝ :=
  -p.1*q.1+p.2.1*q.2.1+p.2.2*q.2.2

noncomputable def additiveActualNormalInduced (ε : ℝ) (r : PlaneVector ℝ) (p : ℝ × ℝ) : Sym2 ℝ :=
  let X := additiveActualNormalEmbed ε r
  let J := fderiv ℝ X p
  let u := J (1,0)
  let v := J (0,1)
  ⟨additiveAmbientMetric u u,additiveAmbientMetric u v,additiveAmbientMetric v v⟩

theorem additiveActualNormalInduced_rankOne (ε : ℝ) (r : PlaneVector ℝ) (p : ℝ × ℝ) :
    additiveActualNormalInduced ε r p = normalRankOneMetric (ε^2) r := by
  unfold additiveActualNormalInduced
  dsimp only
  rw [(additiveActualNormalEmbed ε r).hasFDerivAt.fderiv]
  have hu : additiveActualNormalEmbed ε r (1,0) = ((1:ℝ),(0:ℝ),ε*r.u) := by
    change ((1:ℝ),(0:ℝ),ε*(r.u*1+r.v*0)) = _
    simp
  have hv : additiveActualNormalEmbed ε r (0,1) = ((0:ℝ),(1:ℝ),ε*r.v) := by
    change ((0:ℝ),(1:ℝ),ε*(r.u*0+r.v*1)) = _
    simp
  rw [hu,hv]
  simp only [additiveAmbientMetric,normalRankOneMetric]
  congr 1 <;> ring

theorem additiveFlatDensity_physical_quadratic_limit (T a b : ℝ) (r : PlaneVector ℝ) :
    Tendsto (fun ε : ℝ => (additiveFlatDensity T a b (ε^2) r-
      additiveFlatDensity T a b 0 r)/ε^2)
      (𝓝[≠] (0:ℝ)) (𝓝 ((additiveStress T a b).eval r/2)) := by
  have hc : ContinuousAt (fun ε : ℝ => ε^2) 0 := (continuous_id.pow 2).continuousAt
  have hp : Tendsto (fun ε : ℝ => ε^2) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,?_⟩
    · simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact pow_ne_zero 2 hε
  have hs := (additiveFlatDensity_normal_jet T a b r).tendsto_slope.comp hp
  simpa only [Function.comp_def,slope,sub_zero,vsub_eq_sub,smul_eq_mul,div_eq_mul_inv,mul_comm] using hs

theorem additiveStress_eigenvalue_positive (T a b ev : ℝ) (r : PlaneVector ℝ)
    (hT : 0 < T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : T^2 < 4*a*b)
    (hr : r.u ≠ 0 ∨ r.v ≠ 0)
    (h₀ : (additiveStress T a b).tt*r.u+(additiveStress T a b).ts*r.v = ev*r.u)
    (h₁ : (additiveStress T a b).ts*r.u+(additiveStress T a b).ss*r.v = ev*r.v) :
    0 < ev := by
  have he := (additiveStress_elliptic_iff T a b hT ha hb).2 hd r hr
  have hq : (additiveStress T a b).eval r = ev*(r.u^2+r.v^2) := by
    unfold Sym2.eval
    linear_combination r.u*h₀+r.v*h₁
  rw [hq] at he
  exact pos_of_mul_pos_left he (by positivity)

#print axioms additiveActualNormalInduced_rankOne
#print axioms additiveFlatDensity_physical_quadratic_limit

end SAQG.Foundation
