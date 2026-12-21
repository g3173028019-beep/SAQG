import Gravity.Section27PillowNativeBranch

/-! Exact public cap distance facts on the actual normalized torus
for the arbitrary angular quiet-measure transport. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Set Complex
noncomputable section
set_option maxHeartbeats 700000

theorem actual_pillow_native_old_own_distance (w : Bool×Bool) (z : ℂ)
    (B : Complex.normSq z≤resolvedCutoffSquare) :
    actual_corner_dist_sq 8 8 w.1 w.2
      (pillowFlatTorusCover (wrap (pillowOrientedPlane w z)))=Complex.normSq z := by
  have S : z.re^2+(pillowCornerParity w*z.im)^2=normSq z := by
    rw [mul_pow,pillow_corner_parity_sq,one_mul]
    simp [normSq_apply,pow_two]
  have P : 0≤concreteWeldRadius 4 := by
    have E := concreteWeldRadius_increasing.monotone (show (0:ℝ)≤4 by norm_num)
    rwa [concreteWeldRadius_interior _ (by norm_num)] at E
  have D : resolvedCutoffSquare≤(7:ℝ)^2 :=
    pow_le_pow_left₀ P concreteWeldRadius_outer_bound 2
  have X : |z.re|<16 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    nlinarith only [S,B.trans D,sq_nonneg (pillowCornerParity w*z.im)]
  have Y : |pillowCornerParity w*z.im|<16 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    nlinarith only [S,B.trans D,sq_nonneg z.re]
  exact (actual_pillow_near_old_quarters w _ _ X Y).trans S

theorem actual_pillow_native_old_other_distance (w j : Bool×Bool) (N : j≠w)
    (z : ℂ) (B : Complex.normSq z≤resolvedCutoffSquare) :
    resolvedCutoffSquare<actual_corner_dist_sq 8 8 j.1 j.2
      (pillowFlatTorusCover (wrap (pillowOrientedPlane w z))) := by
  apply lt_of_not_ge
  intro J
  exact Set.disjoint_left.mp (actual_quiet_cap_patch_disjoint j w N) J
    ((actual_pillow_native_old_own_distance w z B).trans_le B)

#print axioms actual_pillow_native_old_own_distance
#print axioms actual_pillow_native_old_other_distance
end
end SAQG.Full.Gravity.ProductScreen

