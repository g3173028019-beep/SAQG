import Gravity.Section27PillowNativeSmoothJoin
import Gravity.Section27JointBranchedPoisson

/-! General arbitrary native smooth P: all actual cap interiors,
including the four true branch points with one jointly smooth H.
The harmonic/particular descent is applied to the resolved original
metric's own right side. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Set Filter Function Complex Metric Laplacian
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1280000

private theorem resolvedCutoffPos : 0<resolvedCutoffSquare := by
  have C := concreteWeldRadius_increasing (show (0:ℝ)<4 by norm_num)
  rw [concreteWeldRadius_interior 0 (by norm_num)] at C
  exact sq_pos_of_pos C

theorem original_actual_general_all_cap_joint_pde
    (F : ℝ) (P : ℝ×FourCoreScreen→ℝ) (U : SpaceTime→ℝ) (H : ℝ×FourCoreScreen→ℝ)
    (I : Set ℝ) (IO : IsOpen I) (S : ActualTimeNativeSmooth I P)
    (C : ContDiffOn ℝ ∞ U (I ×ˢ (univ : Set Plane)))
    (C₀ : ∀ t∈I,ContDiff ℝ ∞ (fun x=>U (t,x)))
    (Per : ∀ t∈I,LatticePeriodic (fun x=>U (t,x)))
    (EvenU : ∀ t∈I,Function.Even (fun x=>U (t,x)))
    (Q : ∀ t∈I,∀ x,H (t,actualPillowPhysicalCover (wrap x))=U (t,x))
    (L : ∀ t∈I,∀ x,rectangularLap pillowPeriods (fun y=>U (t,y)) x=actualGeneralPillowRHS F P (t,x))
    (t : ℝ) (T : t∈I) (w : Bool×Bool) (y : ℂ) (Y : ‖y‖<resolvedCutoffSquare) :
    ContDiffAt ℝ ∞ (generalPillowCapOutput H w) (t,y) ∧
      Δ (fun z=>generalPillowCapOutput H w (t,z)) y=actualGeneralPillowIsoSource F P w (t,y) := by
  by_cases Ny : y=0
  · subst y
    let R := Real.sqrt resolvedCutoffSquare
    have Rp : 0<R := Real.sqrt_pos.2 resolvedCutoffPos
    have Sq : R^2=resolvedCutoffSquare := Real.sq_sqrt resolvedCutoffPos.le
    let u := generalPillowCapInput U w
    let q := actualGeneralPillowIsoSource F P w
    have HU : ContDiffOn ℝ ∞ u (I ×ˢ ball (0:ℂ) R) :=
      (actual_general_cap_input_joint_smooth U I C w).mono
        (fun _ J=>⟨J.1,mem_univ _⟩)
    have HQ : ContDiffOn ℝ ∞ q (I ×ˢ ball (0:ℂ) resolvedCutoffSquare) :=
      actual_general_cap_iso_source_joint_smooth F P I IO S w
    have E : ∀ s∈I,∀ z∈ball (0:ℂ) R,u (s,-z)=u (s,z) := by
      intro s S₀ z _
      exact actual_oriented_cap_periodic_even (fun x=>U (s,x)) (Per s S₀) (EvenU s S₀) w z
    have J : ∀ s∈I,∀ z∈ball (0:ℂ) R,
        Δ (fun y=>u (s,y)) z=(4*Complex.normSq z)*q (s,z^2) := by
      intro s S₀ z Z
      have N : ‖z‖<R := by rwa [mem_ball,dist_zero_right] at Z
      have B : Complex.normSq z≤resolvedCutoffSquare := by
        rw [Complex.normSq_eq_norm_sq,←Sq]
        exact pow_le_pow_left₀ (norm_nonneg _) N.le 2
      exact actual_general_cap_pullback_pde F P U s (C₀ s S₀) (L s S₀) w z B
    obtain ⟨r,R₀,_,RB,g,CG,LG,EG⟩ :=
      actual_joint_branched_poisson_square_descent u q I IO Rp resolvedCutoffPos HU HQ E J
    exact original_actual_general_cap_apex_from_joint_branch_germ F P U H I IO w Q g r
      R₀ RB CG (fun s S₀=>LG s S₀ _ (mem_ball_self (sq_pos_of_pos R₀))) EG t T
  · exact original_actual_general_cap_regular_joint_pde F P U H I IO C C₀ Q L t T w y Y Ny

#print axioms original_actual_general_all_cap_joint_pde
end
end SAQG.Full.Gravity.ProductScreen

