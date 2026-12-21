import Gravity.Section27TimeHarmonicSquare

/-! The one explicit parameter-dependent square descendant is harmonic
on the whole squared disk. Away from the branch point use the exact
square Laplacian chain rule. At the branch point compare the same
explicit integral to the existing one-slice harmonic germ. -/
namespace SAQG.Full.Gravity.ProductScreen
open Set Filter Metric Complex InnerProductSpace Laplacian
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 650000

private theorem norm_root_mem_ball {z : ℂ} {R : ℝ} (R0 : 0≤R)
    (H : z^2∈ball (0:ℂ) (R^2)) : z∈ball (0:ℂ) R := by
  rw [mem_ball_zero_iff,norm_pow] at H
  exact mem_ball_zero_iff.2 ((sq_lt_sq₀ (norm_nonneg z) R0).1 H)

private theorem pointwise_harmonic_square_descendant (f g : ℂ→ℝ) {R : ℝ} (R0 : 0<R)
    (Hf : HarmonicOnNhd f (closedBall (0:ℂ) R)) (Hg : ContDiffOn ℝ ∞ g (ball (0:ℂ) (R^2)))
    (E : ∀ z∈ball (0:ℂ) R,g (z^2)=f z) (W : ∀ z∈ball (0:ℂ) R,f (-z)=f z) :
    HarmonicOnNhd g (ball (0:ℂ) (R^2)) := by
  have Z₀ : HarmonicAt g 0 := by
    have FE : ∀ᶠ z in 𝓝 (0:ℂ), f (-z)=f z := by
      filter_upwards [ball_mem_nhds (0:ℂ) R0] with z Z
      exact W z Z
    obtain ⟨g₀,H₀,E₀⟩ := harmonic_even_germ_descends_square f
      (Hf 0 (mem_closedBall_self R0.le)) FE
    obtain ⟨ε,Hε,HE⟩ := Metric.eventually_nhds_iff.1 E₀
    let r := min ε R
    have r0 : 0<r := lt_min Hε R0
    have EQ : g =ᶠ[𝓝 (0:ℂ)] g₀ := by
      filter_upwards [ball_mem_nhds (0:ℂ) (sq_pos_of_pos r0)] with w wB
      obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (show 0<(2:ℕ) by decide)
      have Z : z∈ball (0:ℂ) r := norm_root_mem_ball r0.le wB
      exact (E z (ball_subset_ball (min_le_right _ _) Z)).trans
        (HE (ball_subset_ball (min_le_left _ _) Z)).symm
    exact (harmonicAt_congr_nhds EQ).2 H₀
  have SZ (w : ℂ) (V : w∈ball (0:ℂ) (R^2)) : ContDiffAt ℝ 2 g w :=
    (Hg.contDiffAt (isOpen_ball.mem_nhds V)).of_le (by simp)
  have P (w : ℂ) (V : w∈ball (0:ℂ) (R^2)) : Δ g w=0 := by
    by_cases w0 : w=0
    · subst w
      exact Z₀.2.eq_of_nhds
    obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (show 0<(2:ℕ) by decide)
    have Z : z∈ball (0:ℂ) R := norm_root_mem_ball R0.le V
    have z0 : z≠0 := by
      intro K
      apply w0
      simp only [K,zero_pow (by decide : (2:ℕ)≠0)]
    have EQ : g ∘ pillowSquare =ᶠ[𝓝 z] f := by
      filter_upwards [isOpen_ball.mem_nhds Z] with y Y
      exact E y Y
    have A : Δ (g ∘ pillowSquare) z=Δ f z := (laplacian_congr_nhds EQ).eq_of_nhds
    rw [pillow_square_laplacian_pullback g z (SZ _ V)] at A
    have B : Δ f z=0 := (Hf z (ball_subset_closedBall Z)).2.eq_of_nhds
    have D : 4*Complex.normSq z≠0 := mul_ne_zero (by norm_num) (Complex.normSq_pos.2 z0).ne'
    exact (mul_eq_zero.1 (A.trans B)).resolve_left D
  intro w V
  refine ⟨SZ w V,?_⟩
  filter_upwards [isOpen_ball.mem_nhds V] with y Y
  exact P y Y

/-- Literal jointly smooth descendant on the whole physical squared disk,
with equality on all its lifted points and harmonicity for every time. -/
theorem actual_joint_even_harmonic_square_descent (f : ComplexSpaceTime→ℝ)
    (I : Set ℝ) (IO : IsOpen I) {R S : ℝ} (R0 : 0<R) (RS : R<S)
    (F : ContDiffOn ℝ ∞ f (I ×ˢ ball (0:ℂ) S))
    (H : ∀ t∈I,HarmonicOnNhd (fun z=>f (t,z)) (closedBall (0:ℂ) R))
    (E : ∀ t∈I,∀ z∈ball (0:ℂ) R,f (t,-z)=f (t,z)) :
    let g := timeHarmonicSquareDescendant R f
    ContDiffOn ℝ ∞ g (I ×ˢ ball (0:ℂ) (R^2)) ∧
      ∀ t∈I,HarmonicOnNhd (fun w=>g (t,w)) (ball (0:ℂ) (R^2)) ∧
        ∀ z∈ball (0:ℂ) R,g (t,z^2)=f (t,z) := by
  intro g
  have G := time_harmonic_square_descendant_smooth f I IO R0 RS F
  have B := time_harmonic_square_descendant_readback f I R0 H E
  refine ⟨G,fun t T=>⟨?_,B t T⟩⟩
  have K : MapsTo (fun w : ℂ=>(t,w)) (ball (0:ℂ) (R^2))
      (I ×ˢ ball (0:ℂ) (R^2)) := fun _ h=>⟨T,h⟩
  have P : ContDiffOn ℝ ∞ (fun w=>g (t,w)) (ball (0:ℂ) (R^2)) :=
    G.comp (contDiff_const.prodMk contDiff_id).contDiffOn K
  exact pointwise_harmonic_square_descendant _ _ R0 (H t T) P (B t T) (E t T)

/-- A given true open lifted product disk suffices; take a fixed half-radius
circle strictly inside the jointly smooth/harmonic source neighborhood. -/
theorem actual_joint_even_harmonic_square_germ (f : ComplexSpaceTime→ℝ)
    (I : Set ℝ) (IO : IsOpen I) {S : ℝ} (S0 : 0<S)
    (F : ContDiffOn ℝ ∞ f (I ×ˢ ball (0:ℂ) S))
    (H : ∀ t∈I,HarmonicOnNhd (fun z=>f (t,z)) (ball (0:ℂ) S))
    (E : ∀ t∈I,∀ z∈ball (0:ℂ) S,f (t,-z)=f (t,z)) :
    let R := S/2
    let g := timeHarmonicSquareDescendant R f
    0<R ∧ ContDiffOn ℝ ∞ g (I ×ˢ ball (0:ℂ) (R^2)) ∧
      ∀ t∈I,HarmonicOnNhd (fun w=>g (t,w)) (ball (0:ℂ) (R^2)) ∧
        ∀ z∈ball (0:ℂ) R,g (t,z^2)=f (t,z) := by
  have A : 0<S/2 := by positivity
  have B : S/2<S := by linarith
  exact ⟨A,actual_joint_even_harmonic_square_descent f I IO A B F
    (fun t T z Z=>H t T z (closedBall_subset_ball B Z))
    (fun t T z Z=>E t T z (ball_subset_ball B.le Z))⟩

#print axioms actual_joint_even_harmonic_square_descent
#print axioms actual_joint_even_harmonic_square_germ

end
end SAQG.Full.Gravity.ProductScreen
