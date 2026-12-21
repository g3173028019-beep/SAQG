import Gravity.Section27PillowArbitraryMetricSource

/-! Joint parameter readback through the ordinary inverse of the
square off the apex; only the singular apex needs the harmonic
descent theorem. -/
namespace SAQG.Full.Gravity.ProductScreen
open Set Filter Function Complex
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1050000

private def realSquareLinearEquiv (z : ℂ) (Z : z≠0) : ℂ ≃L[ℝ] ℂ where
  toLinearEquiv :=
    { toFun := pillowSquareD z
      invFun := fun x=>(2*z)⁻¹*x
      left_inv := by
        intro x
        rw [pillowSquareD_value]
        change (2*z)⁻¹*(2*z*x)=x
        rw [←mul_assoc,inv_mul_cancel₀ (mul_ne_zero (by norm_num) Z),one_mul]
      right_inv := by
        intro x
        rw [pillowSquareD_value,←mul_assoc,mul_inv_cancel₀ (mul_ne_zero (by norm_num) Z),one_mul]
      map_add' := (pillowSquareD z).map_add
      map_smul' := (pillowSquareD z).map_smul }
  continuous_toFun := (pillowSquareD z).continuous
  continuous_invFun := continuous_const.mul continuous_id

theorem actual_joint_regular_square_descent
    (u f : ℝ × ℂ→ℝ) (t : ℝ) (z : ℂ) (NZ : z≠0)
    (U : ContDiffAt ℝ ∞ u (t,z))
    (E : u =ᶠ[𝓝 (t,z)] (fun p=>f (p.1,p.2^2))) :
    ContDiffAt ℝ ∞ f (t,z^2) := by
  have C : ContDiffAt ℝ ∞ pillowSquare z := (contDiff_id.pow 2).contDiffAt
  have D : HasFDerivAt pillowSquare (realSquareLinearEquiv z NZ : ℂ→L[ℝ]ℂ) z :=
    pillow_square_real_derivative z
  have W := C.to_localInverse D (by simp)
  let k := C.localInverse D (by simp)
  have K : k (z^2)=z := C.localInverse_apply_image D (by simp)
  let j : ℝ × ℂ→ℝ × ℂ := fun p=>(p.1,k p.2)
  have J : ContDiffAt ℝ ∞ j (t,z^2) :=
    contDiff_fst.contDiffAt.prodMk (W.comp (t,z^2) contDiff_snd.contDiffAt)
  have P : j (t,z^2)=(t,z) := Prod.ext rfl K
  have U₀ : ContDiffAt ℝ ∞ u (j (t,z^2)) := by rwa [P]
  apply (U₀.comp (t,z^2) J).congr_of_eventuallyEq
  have Q : Tendsto j (𝓝 (t,z^2)) (𝓝 (t,z)) := by rw [←P]; exact J.continuousAt.tendsto
  have S : Tendsto (Prod.snd : ℝ × ℂ→ℂ) (𝓝 (t,z^2)) (𝓝 (z^2)) :=
    continuous_snd.continuousAt.tendsto
  have R : ∀ᶠ w in 𝓝 (z^2), pillowSquare (k w)=w :=
    (C.hasStrictFDerivAt D (by simp)).eventually_right_inverse
  filter_upwards [Q.eventually E,S.eventually R] with p A B
  change f p=u (p.1,k p.2)
  change u (p.1,k p.2)=f (p.1,(k p.2)^2) at A
  exact ((congrArg (fun x=>f (p.1,x)) B).symm.trans A.symm)

#print axioms actual_joint_regular_square_descent
end
end SAQG.Full.Gravity.ProductScreen

