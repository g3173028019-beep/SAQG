import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field

/-! Scope of the §20 regular-part comparison. Equal log coefficients remove
the singular log but leave a finite scale correction and independent cuts.
No premise here asserts the full interacting propagator has this expansion. -/
namespace SAQG.Full.Dynamics
open Set Filter
open scoped Topology
noncomputable section

def withSoftLog (G C : ℝ → ℝ) (L μ : ℝ) (z : ℝ) : ℝ :=
  G z + L * Real.log (z / μ) + C z

theorem same_soft_log_leaves_scale_and_cuts (G H C D : ℝ → ℝ) (L μ ν z : ℝ)
    (hμ : 0 < μ) (hν : 0 < ν) (hz : 0 < z) :
    withSoftLog G C L μ z - withSoftLog H D L ν z =
      G z - H z + L * Real.log (ν / μ) + (C z - D z) := by
  unfold withSoftLog
  rw [Real.log_div hz.ne' hμ.ne', Real.log_div hz.ne' hν.ne',
    Real.log_div hν.ne' hμ.ne']
  ring

/-- Even a convergent extra contribution has to be accounted for, and the
difference of matching scales has exactly the indicated finite effect. -/
theorem same_soft_log_regular_limit (G H C D : ℝ → ℝ) (L μ ν g k : ℝ)
    (hμ : 0 < μ) (hν : 0 < ν)
    (hG : Tendsto (fun z => G z-H z) (𝓝[>] (0:ℝ)) (𝓝 g))
    (hC : Tendsto (fun z => C z-D z) (𝓝[>] (0:ℝ)) (𝓝 k)) :
    Tendsto (fun z => withSoftLog G C L μ z - withSoftLog H D L ν z)
      (𝓝[>] (0:ℝ)) (𝓝 (g + L*Real.log (ν/μ) + k)) := by
  refine ((hG.add tendsto_const_nhds).add hC).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi (0:ℝ))] with z hz
  exact (same_soft_log_leaves_scale_and_cuts G H C D L μ ν z hμ hν hz).symm

/-- The same pole and the same log coefficient alone cannot determine a
finite absolute difference: any finite shift can be carried by a regular
extra term while retaining both common singular terms. -/
theorem same_pole_and_log_do_not_fix_regular_difference
    (F L μ k : ℝ) (hμ : 0 < μ) :
    ∃ G H C D : ℝ → ℝ,
      G = (fun z => (F*z)⁻¹) ∧ H = G ∧ C = (fun _ => k) ∧ D = (fun _ => 0) ∧
      Tendsto (fun z => withSoftLog G C L μ z - withSoftLog H D L μ z)
        (𝓝[>] (0:ℝ)) (𝓝 k) := by
  let P := fun z : ℝ => (F*z)⁻¹
  refine ⟨P,P,(fun _ => k),(fun _ => 0),rfl,rfl,rfl,rfl,?_⟩
  have h := same_soft_log_regular_limit P P (fun _ => k) (fun _ => 0)
    L μ μ 0 k hμ hμ
    (by simpa only [sub_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0)))
    (by simpa only [sub_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => k) (𝓝[>] (0:ℝ)) (𝓝 k)))
  simpa [div_self hμ.ne'] using h

#print axioms same_soft_log_leaves_scale_and_cuts
#print axioms same_soft_log_regular_limit
#print axioms same_pole_and_log_do_not_fix_regular_difference
end
end SAQG.Full.Dynamics
