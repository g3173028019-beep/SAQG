import Gravity.Section27PillowSignedSquare
import Gravity.Section27ActualAngularCapArea

/-! The arbitrary-angular area map is identified with the actual
global corrected pillowcase cover, with exact reflected affine
coordinates and no new local chart representative. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Set Filter Function Complex Laplacian
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1100000

theorem pillow_corner_parity_sq (w : Bool×Bool) : pillowCornerParity w^2=1 := by
  rcases w with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [pillowCornerParity,sheetSign]

def pillowOrientedPlane (w : Bool×Bool) (z : ℂ) : Plane :=
  pillowLocalPlane w z.re (pillowCornerParity w*z.im)

private theorem imagSquare (w : Bool×Bool) (y : ℝ) :
    (pillowCornerParity w*y)^2=y^2 := by
  rw [mul_pow,pillow_corner_parity_sq,one_mul]

private theorem cutoffPositive : 0<resolvedCutoffSquare := by
  have P : 0<concreteWeldRadius 4 := by
    have E := concreteWeldRadius_increasing (show (0:ℝ)<4 by norm_num)
    rwa [concreteWeldRadius_interior _ (by norm_num)] at E
  exact sq_pos_of_pos P

theorem actual_pillow_native_branch_map (w : Bool×Bool) (z : ℂ)
    (H : normSq z≤resolvedCutoffSquare) :
    actualPillowPhysicalCover (wrap (pillowOrientedPlane w z))=
      actualRegisteredPillowCapPoint w (branchPair z) := by
  have B : z.re^2+(pillowCornerParity w*z.im)^2≤resolvedCutoffSquare := by
    rw [imagSquare]
    simpa [normSq_apply,pow_two] using H
  have D : resolvedCutoffSquare≤(7:ℝ)^2 := by
    have P : 0≤concreteWeldRadius 4 := by
      have E := concreteWeldRadius_increasing.monotone (show (0:ℝ)≤4 by norm_num)
      rwa [concreteWeldRadius_interior _ (by norm_num)] at E
    exact pow_le_pow_left₀ P concreteWeldRadius_outer_bound 2
  have A (x y : ℝ) (T : x^2+y^2≤resolvedCutoffSquare) : |x|<16 := by
    apply (sq_lt_sq₀ (abs_nonneg x) (by norm_num)).mp
    rw [sq_abs]
    nlinarith only [T.trans D,sq_nonneg y]
  obtain ⟨q,Q,E⟩ := actual_pillow_near_branch_physical_square w z.re
    (pillowCornerParity w*z.im) (A _ _ B) (A (pillowCornerParity w*z.im) z.re (by linarith)) B
  have R : pillowCornerParity w*(pillowCornerParity w*z.im)=z.im := by
    rw [←mul_assoc,←pow_two,pillow_corner_parity_sq,one_mul]
  rw [R,show (z.re,z.im)=branchPair z from rfl,
    actual_complex_square_is_old_corner_square] at E
  have N : ((actual_four_core_screen_chart w.1 w.2) q).val=
      actualNativePillowCapPoint (branchPair z) := by
    apply actual_cap_isothermal_chart_bijective.injective
    exact E.trans (actual_pillow_cap_branch_readback_complex_square z).symm
  have V : actualNativePillowCapPoint (branchPair z)∈capAreaDisk :=
    N ▸ ((actual_four_core_screen_chart w.1 w.2) q).property
  let C := actual_four_core_screen_chart w.1 w.2
  unfold pillowOrientedPlane
  rw [←Q]
  unfold actualRegisteredPillowCapPoint capCartesianToScreen
  have T : clampCap (actualNativePillowCapPoint (branchPair z))=C q := by
    apply Subtype.ext
    rw [actual_clamp_cap_is_exact _ V]
    exact N.symm
  rw [T,C.symm_apply_apply]

/-- A continuous scalar on the actual corrected quotient, with the true
cap Poisson germs still belonging to the same exact real periodic inverse. -/
theorem actual_annular_inverse_continuous_on_physical_screen
    (F : ℝ) (v : Bool×Bool) (t : ℝ) :
    ∃ U : Plane→ℝ, ∃ H : FourCoreScreen→ℝ,
      Continuous H ∧ LatticePeriodic U ∧ ContDiff ℝ ∞ U ∧
      (∀ x, U (-x)=U x) ∧
      (∀ x, rectangularLap pillowPeriods U x=originalAnnularFourierSource F v t x) ∧
      (∀ x, H (actualPillowPhysicalCover (wrap x)) = U x) ∧
      ∀ w : Bool×Bool, ∃ h : ℂ→ℝ, ContDiffAt ℝ ∞ h 0 ∧
        (Δ h =ᶠ[𝓝 (0:ℂ)] actualAnnularCapFlatRHS F v w t) ∧
        (U ∘ pillowBranchFrame w =ᶠ[𝓝 (0:ℂ)] h ∘ pillowSquare) := by
  obtain ⟨U,P,C,E,L,G⟩ := actual_annular_pillow_all_resolved_cap_germs F v t
  obtain ⟨h,J,K⟩ := actual_lattice_even_inverse_topological_descent U P C.continuous E
  let H := h ∘ actualPillowFourCapHomeomorph.symm
  refine ⟨U,H,J.comp actualPillowFourCapHomeomorph.symm.continuous,P,C,E,L,?_,G⟩
  intro x
  change h (actualPillowFourCapHomeomorph.symm (actualPillowFourCapHomeomorph
    (pillowFlatTorusCover (wrap x))))=U x
  rw [Homeomorph.symm_apply_apply]
  exact K x

#print axioms pillow_corner_parity_sq
#print axioms actual_pillow_native_branch_map
#print axioms actual_annular_inverse_continuous_on_physical_screen
end
end SAQG.Full.Gravity.ProductScreen

