import Gravity.Section27PillowNativeBranch
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Descent of the actual branch equation off the apex uses a smooth
local inverse of the square. At the apex its substitute is the even
harmonic germ, never division by the singular Jacobian. -/
namespace SAQG.Full.Gravity.ProductScreen
open Set Filter Function Complex InnerProductSpace Laplacian
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1000000

private def pillowSquareDerivativeEquiv (z : ℂ) (Z : z≠0) : ℂ ≃L[ℝ] ℂ where
  toLinearEquiv :=
    { toFun := pillowSquareD z
      invFun := fun w => (2*z)⁻¹*w
      left_inv := by
        intro w
        rw [pillowSquareD_value]
        change (2*z)⁻¹*(2*z*w)=w
        rw [←mul_assoc,inv_mul_cancel₀ (mul_ne_zero (by norm_num) Z),one_mul]
      right_inv := by
        intro w
        rw [pillowSquareD_value,←mul_assoc,mul_inv_cancel₀ (mul_ne_zero (by norm_num) Z),one_mul]
      map_add' := (pillowSquareD z).map_add
      map_smul' := (pillowSquareD z).map_smul }
  continuous_toFun := (pillowSquareD z).continuous
  continuous_invFun := continuous_const.mul continuous_id

theorem actual_square_local_inverse_regular_readback (u f : ℂ→ℝ) (z : ℂ) (Z : z≠0)
    (U : ContDiffAt ℝ ∞ u z) (E : u =ᶠ[𝓝 z] f ∘ pillowSquare) :
    ContDiffAt ℝ ∞ f (z^2) ∧
      Δ u z=(4*normSq z)*Δ f (z^2) := by
  have HC : ContDiffAt ℝ ∞ pillowSquare z := (contDiff_id.pow 2).contDiffAt
  have D : HasFDerivAt pillowSquare (pillowSquareDerivativeEquiv z Z : ℂ→L[ℝ]ℂ) z :=
    pillow_square_real_derivative z
  have W := HC.to_localInverse D (by simp)
  let k := HC.localInverse D (by simp)
  have K : k (z^2)=z := HC.localInverse_apply_image D (by simp)
  have T : Tendsto k (𝓝 (z^2)) (𝓝 z) := by
    have V : Tendsto k (𝓝 (z^2)) (𝓝 (k (z^2))) := W.continuousAt.tendsto
    simpa only [K] using V
  have R : ∀ᶠ w in 𝓝 (z^2), pillowSquare (k w)=w :=
    (HC.hasStrictFDerivAt D (by simp)).eventually_right_inverse
  have J : u ∘ k =ᶠ[𝓝 (z^2)] f := by
    filter_upwards [T.eventually E,R] with w A B
    change u (k w)=f (pillowSquare (k w)) at A
    simpa only [Function.comp_apply,B] using A
  have C : ContDiffAt ℝ ∞ f (z^2) := by
    apply ContDiffAt.congr_of_eventuallyEq _ J.symm
    have U' : ContDiffAt ℝ ∞ u (k (z^2)) := by rw [K]; exact U
    exact U'.comp _ W
  refine ⟨C,?_⟩
  rw [(laplacian_congr_nhds E).eq_of_nhds]
  exact pillow_square_laplacian_pullback f z (C.of_le (by simp))

theorem pillow_square_eventually_eq_descends_germ (f g : ℂ→ℝ)
    (E : f ∘ pillowSquare =ᶠ[𝓝 (0:ℂ)] g ∘ pillowSquare) :
    f =ᶠ[𝓝 (0:ℂ)] g := by
  obtain ⟨ε,P,B⟩ := Metric.eventually_nhds_iff.mp E
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (sq_pos_of_pos P)] with w W
  obtain ⟨z,Z⟩ := IsAlgClosed.exists_pow_nat_eq w zero_lt_two
  have N : ‖z‖^2<(ε:ℝ)^2 := by
    have Q : ‖w‖<ε^2 := by simpa [Metric.mem_ball,dist_zero_right] using W
    rwa [←Z,norm_pow] at Q
  have I : dist z 0<ε := by
    rw [dist_zero_right]
    exact (sq_lt_sq₀ (norm_nonneg z) P.le).1 N
  have L := B I
  change f (z^2)=g (z^2) at L
  rwa [Z] at L

/-- Use the checked analytic local solve at the apex and transfer its
derivatives to the *same* pre-existing globally descended scalar. -/
theorem actual_square_existing_scalar_germ (u f rhs : ℂ→ℝ)
    (h : ℂ→ℝ) (H : ContDiffAt ℝ ∞ h 0)
    (L : Δ h =ᶠ[𝓝 (0:ℂ)] rhs)
    (U : u =ᶠ[𝓝 (0:ℂ)] h ∘ pillowSquare)
    (F : u =ᶠ[𝓝 (0:ℂ)] f ∘ pillowSquare) :
    ContDiffAt ℝ ∞ f 0 ∧ (Δ f =ᶠ[𝓝 (0:ℂ)] rhs) := by
  have J := pillow_square_eventually_eq_descends_germ f h (F.symm.trans U)
  refine ⟨H.congr_of_eventuallyEq J,?_⟩
  exact (laplacian_congr_nhds J).trans L

#print axioms actual_square_local_inverse_regular_readback
#print axioms pillow_square_eventually_eq_descends_germ
#print axioms actual_square_existing_scalar_germ
end
end SAQG.Full.Gravity.ProductScreen

