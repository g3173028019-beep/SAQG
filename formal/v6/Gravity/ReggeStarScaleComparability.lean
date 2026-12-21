import Gravity.ReggeMovedSharedHinge

/-! The common chart scale is not a hidden quasiuniform-mesh assumption.
All cells of an actual registered hinge have comparable scales because
they contain the same nonzero physical edge and have bounded inverse
normalized shape. This is local to a star, not to distant cells. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 850000

theorem reference_edge_norm_lower (i j : Vtx) (h : i≠j) :
    1≤‖refVertex j-refVertex i‖ := by
  have hp : ∃ k : Fin 4, |(refVertex j-refVertex i) k|=1 := by
    cases i with
    | none =>
      cases j with
      | none => exact (h rfl).elim
      | some j => exact ⟨j,by simp [refVertex,Pi.sub_apply,axis]⟩
    | some i =>
      cases j with
      | none => exact ⟨i,by simp [refVertex,Pi.sub_apply,axis]⟩
      | some j =>
        have hne : i≠j := fun e => h (congrArg some e)
        exact ⟨j,by simp [refVertex,Pi.sub_apply,axis,hne]⟩
  obtain ⟨k,hk⟩ := hp
  have hn := norm_le_pi_norm (refVertex j-refVertex i) k
  simpa only [Real.norm_eq_abs,hk] using hn

theorem AffineCell.side_length_lower_of_shape (S : AffineCell) (C : ℝ)
    (shape : ‖(S.frame.symm : Coord→L[ℝ] Coord)‖≤C) (i j : Vtx) (hij : i≠j) :
    S.h≤C*‖S.vertex j-S.vertex i‖ := by
  have hn := reference_edge_norm_lower i j hij
  have he : S.frame.symm (S.vertex j-S.vertex i)=S.h • (refVertex j-refVertex i) := by
    rw [S.side_vector,AffineCell.dir,map_smul,ContinuousLinearEquiv.symm_apply_apply]
  calc
    S.h ≤ S.h*‖refVertex j-refVertex i‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hn S.h_nonneg
    _ = ‖S.frame.symm (S.vertex j-S.vertex i)‖ := by
      rw [he,norm_smul,Real.norm_of_nonneg S.h_nonneg]
    _ ≤ C*‖S.vertex j-S.vertex i‖ :=
      ((S.frame.symm : Coord→L[ℝ] Coord).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right shape (norm_nonneg _))

theorem AffineCell.scale_comparable_shared_edge (S T : AffineCell) (C : ℝ) (hC : 0≤C)
    (hS : ‖(S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (hT : ‖(T.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (i j k l : Vtx) (h : i≠j) (h' : k≠l)
    (h₀ : S.vertex i=T.vertex k) (h₁ : S.vertex j=T.vertex l) :
    S.h≤C*T.h ∧ T.h≤C*S.h := by
  constructor
  · have h := S.side_length_lower_of_shape C hS i j h
    rw [h₀,h₁] at h
    exact h.trans (mul_le_mul_of_nonneg_left (T.side_length_le k l) hC)
  · have h := T.side_length_lower_of_shape C hT k l h'
    rw [←h₀,←h₁] at h
    exact h.trans (mul_le_mul_of_nonneg_left (S.side_length_le i j) hC)

theorem PlaneIncidence.registered_star_size_comparable {P : PhysicalNormalPlane}
    (X Y : PlaneIncidence P) (C : ℝ) (hC : 0≤C)
    (hx : ‖(X.after.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (hy : ‖(Y.after.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (hne : P.triangle.tangent (refAxis 0)≠0) :
    X.after.h≤C*Y.after.h ∧ Y.after.h≤C*X.after.h := by
  obtain ⟨i,hi⟩ := X.triangleVertex_in_after none
  obtain ⟨j,hj⟩ := X.triangleVertex_in_after (some 0)
  obtain ⟨k,hk⟩ := Y.triangleVertex_in_after none
  obtain ⟨l,hl⟩ := Y.triangleVertex_in_after (some 0)
  have hv : P.triangle.vertex none≠P.triangle.vertex (some 0) := by
    intro he
    apply hne
    rw [←P.triangle.vertex_spoke 0,he,sub_self]
  have hn₁ : i≠j := fun he => hv (hi.trans ((congrArg X.after.vertex he).trans hj.symm))
  have hn₂ : k≠l := fun he => hv (hk.trans ((congrArg Y.after.vertex he).trans hl.symm))
  exact X.after.scale_comparable_shared_edge Y.after C hC hx hy i j k l hn₁ hn₂
    (hi.symm.trans hk) (hj.symm.trans hl)

end
end SAQG.Sections.Gravity.ReggeInterpolation
