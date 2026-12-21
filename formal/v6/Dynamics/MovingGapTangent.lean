import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.LeftRightNhds

/-! Interior saturated kinetic reserve: first derivatives match, and the
second difference is nonnegative on every literal line of controls. -/
namespace SAQG.Full.Dynamics
open Set Filter
open scoped Topology
noncomputable section

private theorem second_of_local_min {f : ℝ → ℝ} {x : ℝ}
    (hmin : IsLocalMin f x) (hc : ContinuousAt f x) :
    0≤deriv (deriv f) x := by
  by_contra! h
  have hneg := deriv_neg_right_of_sign_deriv
    ((eventually_nhdsWithin_sign_eq_of_deriv_neg h hmin.deriv_eq_zero).filter_mono
      nhdsWithin_le_nhds)
  have hn : ∀ᶠ t in 𝓝[>] x, deriv f t < 0 ∧ f x≤f t :=
    hneg.and (hmin.filter_mono nhdsWithin_le_nhds)
  obtain ⟨a,ha,hN⟩ := ((tfae_mem_nhdsGT (lt_add_one x) _).out 1 5).mp hn
  have hxa : x<a := mem_Ioi.mp ha
  let b := (x+a)/2
  have hb : b ∈ Ioo x a := ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  have hcI : ContinuousOn f (Icc x b) := by
    intro t ht
    rcases ht.1.eq_or_lt with ht₀|ht₁
    · subst t
      exact hc.continuousWithinAt
    · exact (differentiableAt_of_deriv_ne_zero
        ((hN ⟨ht₁,ht.2.trans_lt hb.2⟩).1).ne).continuousAt.continuousWithinAt
  have hf : StrictAntiOn f (Icc x b) :=
    strictAntiOn_of_deriv_neg (convex_Icc x b) hcI (by
      intro t ht
      rw [interior_Icc] at ht
      exact (hN ⟨ht.1,ht.2.trans hb.2⟩).1)
  have hlt := hf (left_mem_Icc.mpr hb.1.le) (right_mem_Icc.mpr hb.1.le) hb.1
  exact (not_lt_of_ge (hN hb).2) hlt

theorem saturated_reserve_tangent {F G : ℝ → ℝ} {x f₁ g₁ f₂ g₂ : ℝ}
    (he : F x=G x)
    (hpos : ∀ᶠ t in 𝓝 x, 0≤F t-G t)
    (hF : HasDerivAt F f₁ x) (hG : HasDerivAt G g₁ x)
    (hFn : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ F t)
    (hGn : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ G t)
    (hFF : HasDerivAt (deriv F) f₂ x) (hGG : HasDerivAt (deriv G) g₂ x) :
    f₁=g₁ ∧ g₂≤f₂ := by
  have hm : IsLocalMin (fun t => F t-G t) x := by
    filter_upwards [hpos] with t ht
    simpa only [he,sub_self] using ht
  have h₁ := hm.hasDerivAt_eq_zero (hF.sub hG)
  have hd : (deriv (fun t => F t-G t)) =ᶠ[𝓝 x] fun t => deriv F t-deriv G t := by
    filter_upwards [hFn,hGn] with t ht hu
    exact (ht.hasDerivAt.sub hu.hasDerivAt).deriv
  have h₂ := (hFF.sub hGG).congr_of_eventuallyEq hd
  have h₀ := second_of_local_min hm (hF.sub hG).continuousAt
  rw [h₂.deriv] at h₀
  exact ⟨sub_eq_zero.mp h₁, sub_nonneg.mp h₀⟩

/-- Hessian statement along all directions. The line derivative of the
residual is evaluated with the actual two Frechet derivatives. -/
theorem saturated_reserve_hessian_nonnegative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (x : E)
    (hD : ∀ y, HasFDerivAt f (D y) y)
    (hH : HasFDerivAt D H x) (hmin : IsLocalMin f x) :
    (D x=0) ∧ ∀ v : E, 0≤H v v := by
  refine ⟨(hD x).fderiv.symm.trans hmin.fderiv_eq_zero,?_⟩
  intro v
  let L := fun t : ℝ => x+t • v
  have hL (t : ℝ) : HasDerivAt L v t :=
    by simpa only [L,id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have hL₀ : L 0=x := by simp [L]
  have d1 (t : ℝ) : HasDerivAt (f ∘ L) (D (L t) v) t :=
    (hD (L t)).comp_hasDerivAt t (hL t)
  have d2 : HasDerivAt (fun t : ℝ => D (L t) v) (H v v) 0 := by
    have h := (hH.comp_hasDerivAt_of_eq 0 (hL 0) hL₀.symm).clm_apply
      (hasDerivAt_const 0 v)
    simpa only [ContinuousLinearMap.map_zero,add_zero,Function.comp_apply] using h
  have ev : deriv (f ∘ L) = fun t => D (L t) v := funext fun t => (d1 t).deriv
  have hm : IsLocalMin f (L 0) := by simpa only [hL₀] using hmin
  have hmin' : IsLocalMin (f ∘ L) 0 := hm.comp_continuous (hL 0).continuousAt
  have hp := second_of_local_min hmin' (d1 0).continuousAt
  rw [ev,d2.deriv] at hp
  exact hp

#print axioms saturated_reserve_tangent
#print axioms saturated_reserve_hessian_nonnegative
end
end SAQG.Full.Dynamics
