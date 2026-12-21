import Release.RecordPositiveMetric

/-! Exact bounded inverse of the physical rank-one kinetic coordinate map. -/
namespace SAQG.Release.RecordPositiveMetric
open ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def coordinateLinear (χ : ℝ) (v : G) : G →L[ℂ] G :=
  ContinuousLinearMap.id ℂ G - (((weight χ v : ℂ) • innerSL ℂ v).smulRight v)

def coordinateLinearInverse (χ : ℝ) (v : G) : G →L[ℂ] G :=
  ContinuousLinearMap.id ℂ G +
    ((((weight χ v / gapRoot χ v : ℝ) : ℂ) • innerSL ℂ v).smulRight v)

theorem coordinateLinear_apply (χ : ℝ) (v g : G) :
    coordinateLinear χ v g = coordinate χ v g := rfl

theorem coordinateLinearInverse_apply (χ : ℝ) (v g : G) :
    coordinateLinearInverse χ v g =
      g + ((((weight χ v / gapRoot χ v : ℝ) : ℂ)) * inner ℂ v g) • v := rfl

theorem coordinate_overlap (χ : ℝ) (v g : G) (hκ : 0<1-χ*‖v‖^2) :
    inner ℂ v (coordinateLinear χ v g) = (gapRoot χ v : ℂ)*inner ℂ v g := by
  rw [coordinateLinear_apply,coordinate,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
  have H := congrArg Complex.ofReal (coefficient_identities χ v hκ).2.1
  push_cast at H
  linear_combination -(inner ℂ v g)*H

theorem coordinateInverse_overlap (χ : ℝ) (v g : G) (hκ : 0<1-χ*‖v‖^2) :
    inner ℂ v (coordinateLinearInverse χ v g) = inner ℂ v g/(gapRoot χ v : ℂ) := by
  have hμ : (gapRoot χ v : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (coefficient_identities χ v hκ).1.ne'
  rw [coordinateLinearInverse_apply,inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
  have H := congrArg Complex.ofReal (coefficient_identities χ v hκ).2.1
  push_cast at H ⊢
  field_simp [hμ]
  linear_combination (inner ℂ v g)*H

theorem coordinateLinear_left_inv (χ : ℝ) (v g : G) (hκ : 0<1-χ*‖v‖^2) :
    coordinateLinearInverse χ v (coordinateLinear χ v g) = g := by
  have hμ : (gapRoot χ v : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (coefficient_identities χ v hκ).1.ne'
  rw [coordinateLinearInverse_apply,coordinate_overlap χ v _ hκ,coordinateLinear_apply,coordinate]
  push_cast
  have E : (weight χ v : ℂ)/(gapRoot χ v : ℂ)*
      ((gapRoot χ v : ℂ)*inner ℂ v g)=(weight χ v : ℂ)*inner ℂ v g := by field_simp [hμ]
  rw [E,sub_add_cancel]

theorem coordinateLinear_right_inv (χ : ℝ) (v g : G) (hκ : 0<1-χ*‖v‖^2) :
    coordinateLinear χ v (coordinateLinearInverse χ v g) = g := by
  rw [coordinateLinear_apply,coordinate,coordinateInverse_overlap χ v _ hκ,
    coordinateLinearInverse_apply]
  push_cast
  rw [div_mul_eq_mul_div, ←mul_div_assoc, add_sub_cancel_right]

def coordinateEquiv (χ : ℝ) (v : G) (hκ : 0<1-χ*‖v‖^2) : G ≃L[ℂ] G where
  toLinearEquiv :=
    { toLinearMap := (coordinateLinear χ v).toLinearMap
      invFun := coordinateLinearInverse χ v
      left_inv := fun g => coordinateLinear_left_inv χ v g hκ
      right_inv := fun g => coordinateLinear_right_inv χ v g hκ }
  continuous_toFun := (coordinateLinear χ v).continuous
  continuous_invFun := (coordinateLinearInverse χ v).continuous

#print axioms coordinateLinear_left_inv
#print axioms coordinateLinear_right_inv
#print axioms coordinateEquiv
end
end SAQG.Release.RecordPositiveMetric
