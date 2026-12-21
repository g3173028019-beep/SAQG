import Dynamics.Moments
import Mathlib.Analysis.Calculus.MeanValue

/-! §15.4 load-off argument: only positive interior mixed derivatives
and continuous right limits at the two load-off edges are needed.
No differentiability at a zero-load preparation is assumed. -/
namespace SAQG.Full.Dynamics
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 310000

private theorem positive_constant_of_zero_derivative (f : ℝ→ℝ)
    (D : ∀ x>0, HasDerivAt f 0 x) {a b : ℝ} (A : 0<a) (B : 0<b) : f a=f b := by
  have E {s t : ℝ} (S : 0<s) (T : s≤t) : f t=f s := by
    have C : ContinuousOn f (Icc s t) :=
      fun x hx => (D x (S.trans_le hx.1)).continuousAt.continuousWithinAt
    exact constant_of_has_deriv_right_zero C
      (fun x hx => (D x (S.trans_le hx.1)).hasDerivWithinAt) t ⟨T,le_rfl⟩
  rcases le_total a b with h|h
  · exact (E A h).symm
  · exact E B h

private theorem positive_const_value_of_right_limit (f : ℝ→ℝ)
    (D : ∀ x>0, HasDerivAt f 0 x)
    (L : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0)) {x : ℝ} (X : 0<x) :
    f x=0 := by
  have F : f =ᶠ[𝓝[>] (0:ℝ)] fun _ => f x := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
    exact positive_constant_of_zero_derivative f D ht X
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' F.symm) L

theorem shear_gamma_vanishes_at_a_common_gap_edge (gamma F : ℝ→ℝ) (s₀ : ℝ)
    (C : Tendsto gamma (𝓝[>] (0:ℝ)) (𝓝 (gamma 0)))
    (S : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0))
    (H : ∀ᶠ x in 𝓝[>] (0:ℝ), 0≤-2*gamma x ∧ -2*gamma x≤F x/s₀) :
    gamma 0=0 := by
  have E := C.const_mul (-2)
  have L := le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=(0:ℝ))) E (H.mono (fun _ h => h.1))
  have U := le_of_tendsto_of_tendsto E (S.div_const s₀) (H.mono (fun _ h => h.2))
  simp only [zero_div] at U
  linarith

theorem shear_load_edge_mixed_uniqueness (H B : ℝ→ℝ→ℝ)
    (Dh : ∀ a>0, ∀ b>0, HasDerivAt (H a) (B a b) b)
    (Dab : ∀ a>0, ∀ b>0, HasDerivAt (fun a => B a b) 0 a)
    (Ha : ∀ b>0, Tendsto (fun a => H a b) (𝓝[>] (0:ℝ)) (𝓝 0))
    (Hb : ∀ a>0, Tendsto (H a) (𝓝[>] (0:ℝ)) (𝓝 0))
    {a b : ℝ} (A : 0<a) (P : 0<b) :
    H a b=0 := by
  have L (x : ℝ) (X : 0<x) : H a b=H x b := by
    have Dx (u : ℝ) (U : 0<u) : HasDerivAt (fun u => H a u-H x u) 0 u := by
      have E : B a u=B x u := positive_constant_of_zero_derivative _
        (fun t T => Dab t T u U) A X
      have D := (Dh a A u U).fun_sub (Dh x X u U)
      simpa only [E,sub_self] using D
    have Ax : Tendsto (fun u => H a u-H x u) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [sub_self] using (Hb a A).sub (Hb x X)
    exact sub_eq_zero.1 (positive_const_value_of_right_limit _ Dx Ax P)
  have E : (fun u => H u b)=ᶠ[𝓝[>] (0:ℝ)] fun _ => H a b := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with u hu
    exact (L u hu).symm
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' E.symm) (Ha b P)

theorem shear_load_edge_fixes_absolute_gamma (gamma Fprime B : ℝ→ℝ→ℝ)
    (Dh : ∀ a>0, ∀ b>0, HasDerivAt (fun u => gamma a u-Fprime a u/12) (B a b) b)
    (Dab : ∀ a>0, ∀ b>0, HasDerivAt (fun a => B a b) 0 a)
    (Ha : ∀ b>0, Tendsto (fun a => gamma a b-Fprime a b/12) (𝓝[>] (0:ℝ)) (𝓝 0))
    (Hb : ∀ a>0, Tendsto (fun b => gamma a b-Fprime a b/12) (𝓝[>] (0:ℝ)) (𝓝 0))
    {a b : ℝ} (A : 0<a) (P : 0<b) :
    gamma a b=Fprime a b/12 :=
  sub_eq_zero.1 (shear_load_edge_mixed_uniqueness (fun a b => gamma a b-Fprime a b/12) B Dh Dab Ha Hb A P)

#print axioms shear_gamma_vanishes_at_a_common_gap_edge
#print axioms shear_load_edge_fixes_absolute_gamma
end
end SAQG.Full.Dynamics
