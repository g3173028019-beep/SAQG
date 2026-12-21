import Gravity.ReggeVertexDisplacement

/-! The piecewise affine map carrying actual old vertices to their
new smooth chart coordinates has the correct derivative estimate on
each registered four-cell. No global injectivity or mesh preservation
is assumed or concluded by the single-cell statement. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Metric AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 800000

theorem AffineCell.vertexJacobian_approx_of_secants (S : AffineCell) (h : 0<S.h)
    (Ψ : Coord→Coord) (L : Coord→L[ℝ] Coord) (C κ : ℝ) (hC : 0≤C) (hκ : 0≤κ)
    (shape : ‖(S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (secants : ∀ i : Fin 4,
      ‖Ψ (S.vertex (some i))-Ψ (S.vertex none)-L (S.vertex (some i)-S.vertex none)‖≤κ*S.h^2) :
    ‖S.vertexJacobian Ψ-L‖≤4*C*κ*S.h := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have hL : L z=∑ i : Fin 4,S.directionCoeffs z i • L (S.vertex (some i)-S.vertex none) := by
    calc
      _ = L (∑ i : Fin 4,S.directionCoeffs z i • S.physicalLinear (refAxis i)) :=
        congrArg L (S.direction_expansion h z).symm
      _ = _ := by simp only [map_sum,map_smul,S.physical_spoke]
  change ‖S.vertexJacobian Ψ z-L z‖≤_
  rw [S.vertexJacobian_apply,hL,←Finset.sum_sub_distrib]
  simp only [←smul_sub]
  have hb (i : Fin 4) : ‖S.directionCoeffs z i‖≤C*‖z‖/S.h := by
    have hv : ‖S.frame.symm z i‖≤C*‖z‖ :=
      (norm_le_pi_norm (S.frame.symm z) i).trans
        (((S.frame.symm : Coord→L[ℝ] Coord).le_opNorm z).trans
          (mul_le_mul_of_nonneg_right shape (norm_nonneg _)))
    unfold AffineCell.directionCoeffs
    rw [norm_div,Real.norm_of_nonneg S.h_nonneg]
    exact div_le_div_of_nonneg_right hv S.h_nonneg
  let V := fun i : Fin 4 =>
    S.directionCoeffs z i • (Ψ (S.vertex (some i))-Ψ (S.vertex none)-L (S.vertex (some i)-S.vertex none))
  change ‖∑ i : Fin 4,V i‖≤_
  calc
    _ ≤ ∑ i : Fin 4,‖V i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, ((C*‖z‖/S.h)*(κ*S.h^2)) := by
      apply Finset.sum_le_sum
      intro i _
      unfold V
      rw [norm_smul]
      exact mul_le_mul (hb i) (secants i) (norm_nonneg _) (by positivity)
    _ = 4*C*κ*S.h*‖z‖ := by
      simp
      field_simp [h.ne'] <;> ring

/-- Actual vertex interpolation, from only the ordinary smooth
coordinate Jacobian and a first-derivative drift bound on the cell
ball used in the source. -/
theorem AffineCell.smoothChart_vertexJacobian_error (S : AffineCell) (h : 0<S.h)
    (Ψ : Coord→Coord) (C κ : ℝ) (hC : 0≤C) (hκ : 0≤κ)
    (shape : ‖(S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (hDiff : ∀ x∈closedBall S.base S.h,DifferentiableAt ℝ Ψ x)
    (hDrift : ∀ x∈closedBall S.base S.h,
      ‖fderiv ℝ Ψ x-fderiv ℝ Ψ S.base‖≤κ*‖x-S.base‖) :
    ‖S.vertexJacobian Ψ-fderiv ℝ Ψ S.base‖≤4*C*κ*S.h := by
  let L := fderiv ℝ Ψ S.base
  let f := fun x : Coord => Ψ x-L x
  have hd (x : Coord) (hx : x∈closedBall S.base S.h) :
      HasFDerivAt f (fderiv ℝ Ψ x-L) x := (hDiff x hx).hasFDerivAt.sub L.hasFDerivAt
  have hb (x : Coord) (hx : x∈closedBall S.base S.h) : ‖fderiv ℝ f x‖≤κ*S.h := by
    rw [(hd x hx).fderiv]
    exact (hDrift x hx).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hx) hκ)
  have hvtx (i : Vtx) : S.vertex i∈closedBall S.base S.h :=
    S.simplex_subset_ball (subset_convexHull ℝ _ ⟨i,rfl⟩)
  apply S.vertexJacobian_approx_of_secants h Ψ L C κ hC hκ shape
  intro i
  have hnorm := (convex_closedBall S.base S.h).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hd x hx).differentiableAt) hb (hvtx none) (hvtx (some i))
  have hr : f (S.vertex (some i))-f (S.vertex none)=
      Ψ (S.vertex (some i))-Ψ (S.vertex none)-L (S.vertex (some i)-S.vertex none) := by
    unfold f
    rw [map_sub]
    abel
  rw [←hr]
  calc
    _ ≤ (κ*S.h)*‖S.vertex (some i)-S.vertex none‖ := hnorm
    _ ≤ (κ*S.h)*S.h := mul_le_mul_of_nonneg_left (S.side_length_le none (some i)) (by positivity)
    _ = _ := by ring

end
end SAQG.Sections.Gravity.ReggeInterpolation
