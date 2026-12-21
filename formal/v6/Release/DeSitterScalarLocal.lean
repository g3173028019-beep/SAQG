import Release.ConformalScalarKG
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Actual local initial-value existence for every scalar mass and
spatial Fourier mode in the de Sitter chart. A smooth autonomous
three-real-dimensional lifted system constructs the curve; the time
coordinate is proved equal to conformal time, not assumed. -/
namespace SAQG.Release.ConformalScalarKG
open MeasureTheory Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 1300000

def modeField (p massSq : ℝ) (x : ℝ×ℝ×ℝ) : ℝ×ℝ×ℝ :=
  (1,x.2.2,-(p^2+(massSq-2)*(deSitterScale x.1)^2)*x.2.1)

theorem modeField_smooth (p massSq : ℝ) :
    ContDiffAt ℝ 1 (modeField p massSq) (0,0,1) := by
  have hu : ContDiffAt ℝ 1 (fun x : ℝ × ℝ × ℝ => 1-x.1) (0,0,1) := by fun_prop
  have ha : ContDiffAt ℝ 1 (fun x : ℝ × ℝ × ℝ => deSitterScale x.1) (0,0,1) :=
    hu.inv (by norm_num)
  unfold modeField
  fun_prop

theorem deSitter_local_massive_solution (p massSq : ℝ) :
    ∃ T : ℝ, 0<T ∧ T<1 ∧
      ∃ u v : ℝ→ℝ, u 0=0 ∧ v 0=1 ∧
        (∀ t∈Icc 0 T, HasDerivAt u (v t) t) ∧
        (∀ t∈Icc 0 T, HasDerivAt v (-(p^2+(massSq-2)*(deSitterScale t)^2)*u t) t) := by
  obtain ⟨γ,hγ₀,ε,hε,hγ⟩ :=
    (modeField_smooth p massSq).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  let T : ℝ := min (ε/2) (1/2)
  have hT : 0<T := lt_min (by positivity) (by norm_num)
  have hT₁ : T<1 := (min_le_right _ _).trans_lt (by norm_num)
  have htI (t : ℝ) (ht : t∈Icc 0 T) : t∈Ioo (0-ε) (0+ε) := by
    exact ⟨by linarith [ht.1],by linarith [ht.2,min_le_left (ε/2) (1/2:ℝ)]⟩
  let tau := fun t => (γ t).1
  have hτ (t : ℝ) (ht : t∈Icc 0 T) : HasDerivAt tau 1 t := by
    have HD := ((hγ t (htI t ht)).hasFDerivAt.fst).hasDerivAt
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply_one] at HD
    exact HD
  have eτ (t : ℝ) (ht : t∈Icc 0 T) : tau t=t := by
    have htau0 : tau 0=0 := by simp [tau,hγ₀]
    exact eq_of_has_deriv_right_eq (f:=tau) (g:=id) (f':=fun _=>1)
      (fun y hy => (hτ y ⟨hy.1,hy.2.le⟩).hasDerivWithinAt)
      (fun y _ => (hasDerivAt_id y).hasDerivWithinAt)
      (fun y hy => (hτ y hy).continuousAt.continuousWithinAt)
      continuous_id.continuousOn htau0 t ht
  let u := fun t => (γ t).2.1
  let v := fun t => (γ t).2.2
  refine ⟨T,hT,hT₁,u,v,by simp [u,hγ₀],by simp [v,hγ₀],?_,?_⟩
  · intro t ht
    have HD := ((hγ t (htI t ht)).hasFDerivAt.snd.fst).hasDerivAt
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply_one] at HD
    exact HD
  · intro t ht
    have H := ((hγ t (htI t ht)).hasFDerivAt.snd.snd).hasDerivAt
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply_one] at H
    change HasDerivAt v (-(p^2+(massSq-2)*(deSitterScale (tau t))^2)*u t) t at H
    rwa [eτ t ht] at H

#print axioms deSitter_local_massive_solution
end
end SAQG.Release.ConformalScalarKG
