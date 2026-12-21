import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Finite codimension-one variational bridge used by the two physical
loaded-spin trial states. There is no infinite-domain assumption. -/
noncomputable section
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 900000

theorem normalized_two_trial_hits_codimension_one
    {W : Type*} [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]
    (P : Submodule ℝ W) (x y : W)
    (hP : Module.finrank ℝ W ≤ Module.finrank ℝ P+1) :
    ∃ a b : ℝ, a^2+b^2=1 ∧ a • x+b • y ∈ P := by
  let F : (Fin 2→ℝ) →ₗ[ℝ] (W ⧸ P) :=
    { toFun := fun c=>P.mkQ (c 0 • x+c 1 • y)
      map_add' := by
        intro a b
        simp only [Pi.add_apply,add_smul,map_add]
        abel
      map_smul' := by
        intro t a
        simp only [Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply]
        rw [← smul_add,map_smul] }
  have hDim := Submodule.finrank_quotient_add_finrank P
  have hFin : Module.finrank ℝ (W ⧸ P) ≤ 1 := by omega
  have hNon : ¬ Function.Injective F := by
    intro h
    have H := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_fin_fun] at H
    omega
  obtain ⟨p,q,hEq,hne⟩ := Function.not_injective_iff.1 hNon
  let a := p 0-q 0
  let b := p 1-q 1
  have hMem : a • x+b • y ∈ P := by
    have H : F (p-q)=0 := by rw [map_sub,hEq,sub_self]
    change P.mkQ (a • x+b • y)=0 at H
    exact (Submodule.Quotient.mk_eq_zero P).1 H
  have hNZ : a≠0 ∨ b≠0 := by
    by_contra! H
    apply hne
    funext i
    fin_cases i
    · exact sub_eq_zero.mp H.1
    · exact sub_eq_zero.mp H.2
  have hPos : 0 < a^2+b^2 := by
    rcases hNZ with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  let r := Real.sqrt (a^2+b^2)
  have hr : 0 < r := Real.sqrt_pos.2 hPos
  refine ⟨a/r,b/r,?_,?_⟩
  · rw [div_pow,div_pow,← add_div,show r^2=a^2+b^2 from Real.sq_sqrt hPos.le,div_self hPos.ne']
  · convert P.smul_mem r⁻¹ hMem using 1
    simp [div_eq_mul_inv,smul_add,smul_smul,mul_comm]

#print axioms normalized_two_trial_hits_codimension_one
end SAQG.Full.Dynamics.DoubleArm
