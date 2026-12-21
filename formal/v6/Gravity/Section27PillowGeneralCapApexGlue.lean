import Gravity.Section27PillowGeneralCapRegular

/-! At an actual cap apex, the jointly smooth branched germ from
harmonic descent is proved to equal the same continuous physical H on
an open space-time neighbourhood. No division by the Jacobian at zero. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Set Filter Function Complex InnerProductSpace Laplacian Metric
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1050000

theorem original_actual_general_cap_apex_from_joint_branch_germ
    (F : ℝ) (P : ℝ×FourCoreScreen→ℝ) (U : SpaceTime→ℝ) (H : ℝ×FourCoreScreen→ℝ)
    (I : Set ℝ) (IO : IsOpen I) (w : Bool×Bool)
    (Q : ∀ t∈I,∀ x,H (t,actualPillowPhysicalCover (wrap x))=U (t,x))
    (g : ℝ × ℂ→ℝ) (r : ℝ) (R : 0<r) (B : r^2≤resolvedCutoffSquare)
    (C : ContDiffOn ℝ ∞ g (I ×ˢ ball (0:ℂ) (r^2)))
    (L : ∀ t∈I, Δ (fun z=>g (t,z)) 0=actualGeneralPillowIsoSource F P w (t,0))
    (E : ∀ t∈I, ∀ z∈ball (0:ℂ) r, g (t,z^2)=generalPillowCapInput U w (t,z))
    (t : ℝ) (T : t∈I) :
    ContDiffAt ℝ ∞ (generalPillowCapOutput H w) (t,0) ∧
      Δ (fun z=>generalPillowCapOutput H w (t,z)) 0=actualGeneralPillowIsoSource F P w (t,0) := by
  let h := generalPillowCapOutput H w
  have A : EqOn h g (I ×ˢ ball (0:ℂ) (r^2)) := by
    rintro ⟨s,y⟩ ⟨S,Y⟩
    obtain ⟨z,Z⟩ := IsAlgClosed.exists_pow_nat_eq y zero_lt_two
    have M : normSq z=‖y‖ := by rw [←Z,norm_pow,normSq_eq_norm_sq]
    have R₀ : ‖y‖<r^2 := by
      simpa only [mem_ball,dist_zero_right] using Y
    have P₀ : normSq z≤resolvedCutoffSquare := by rw [M]; exact R₀.le.trans B
    have D : z∈ball (0:ℂ) r := by
      rw [mem_ball,dist_zero_right]
      apply (sq_lt_sq₀ (norm_nonneg _) R.le).1
      rw [←normSq_eq_norm_sq,M]
      exact R₀
    have V := actual_general_cap_pullback_value U H s (Q s S) w z P₀
    rw [Z] at V
    have J := E s S z D
    rw [Z] at J
    exact V.symm.trans J.symm
  have O : I ×ˢ ball (0:ℂ) (r^2)∈𝓝 (t,(0:ℂ)) :=
    (IO.prod isOpen_ball).mem_nhds ⟨T,mem_ball_self (sq_pos_of_pos R)⟩
  have J : h =ᶠ[𝓝 (t,(0:ℂ))] g := by
    filter_upwards [O] with p V
    exact A V
  refine ⟨(C.contDiffAt O).congr_of_eventuallyEq J,?_⟩
  have W : (fun z=>h (t,z)) =ᶠ[𝓝 (0:ℂ)] (fun z=>g (t,z)) := by
    filter_upwards [ball_mem_nhds (0:ℂ) (sq_pos_of_pos R)] with z Z
    exact A ⟨T,Z⟩
  exact ((laplacian_congr_nhds W).eq_of_nhds).trans (L t T)

#print axioms original_actual_general_cap_apex_from_joint_branch_germ
end
end SAQG.Full.Gravity.ProductScreen

