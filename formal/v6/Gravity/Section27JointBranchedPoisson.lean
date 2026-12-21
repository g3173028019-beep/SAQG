import Gravity.Section27LocalComplexTimePoisson
import Gravity.Section27TimeHarmonicSquareEquation

/-! A genuine joint-time inhomogeneous descent through the square.
The same physical scalar particular is lifted and subtracted before
using the paired harmonic descendant. Both the PDE and the pullback
identity hold at the branch point, with the original factor 4|z|². -/
namespace SAQG.Full.Gravity.ProductScreen
open Set Filter Metric Complex InnerProductSpace Laplacian
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 750000

private theorem square_mem_centered_disk {r : ℝ} (r0 : 0≤r)
    {z : ℂ} (Z : z∈ball (0:ℂ) r) : z^2∈ball (0:ℂ) (r^2) := by
  rw [mem_ball_zero_iff,norm_pow]
  exact (sq_lt_sq₀ (norm_nonneg z) r0).2 (mem_ball_zero_iff.1 Z)

/-- An even jointly smooth lift with the literal squared-coordinate
inhomogeneous equation determines one jointly smooth, real, original
physical scalar near the apex. No globally smooth source is required. -/
theorem actual_joint_branched_poisson_square_descent (u q : ComplexSpaceTime→ℝ)
    (I : Set ℝ) (IO : IsOpen I) {R S : ℝ} (Rpos : 0<R) (Spos : 0<S)
    (HU : ContDiffOn ℝ ∞ u (I ×ˢ ball (0:ℂ) R))
    (HQ : ContDiffOn ℝ ∞ q (I ×ˢ ball (0:ℂ) S))
    (E : ∀ t∈I,∀ z∈ball (0:ℂ) R,u (t,-z)=u (t,z))
    (P : ∀ t∈I,∀ z∈ball (0:ℂ) R,
      Δ (fun y=>u (t,y)) z=(4*Complex.normSq z)*q (t,z^2)) :
    ∃ r : ℝ, 0<r ∧ r≤R ∧ r^2≤S ∧ ∃ h : ComplexSpaceTime→ℝ,
      ContDiffOn ℝ ∞ h (I ×ˢ ball (0:ℂ) (r^2)) ∧
      (∀ t∈I,∀ w∈ball (0:ℂ) (r^2), Δ (fun y=>h (t,y)) w=q (t,w)) ∧
      ∀ t∈I,∀ z∈ball (0:ℂ) r,h (t,z^2)=u (t,z) := by
  obtain ⟨σ,σ0,σS,p,HP,HPs⟩ := actual_local_time_complex_poisson_particular q I IO Spos HQ
  let a := min R (min (1:ℝ) σ)
  have a0 : 0<a := lt_min Rpos (lt_min zero_lt_one σ0)
  have aR : a≤R := min_le_left _ _
  have a1 : a≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have aσ : a≤σ := (min_le_right _ _).trans (min_le_right _ _)
  have a2σ : a^2≤σ := (by nlinarith only [mul_nonneg a0.le (sub_nonneg.2 a1)] :
    a^2≤a).trans aσ
  let V := fun s : ComplexSpaceTime=>(s.1,s.2^2)
  let f := fun s : ComplexSpaceTime=>u s-p (V s)
  have VS : ContDiff ℝ ∞ V := contDiff_fst.prodMk (contDiff_snd.pow 2)
  have VM : MapsTo V (I ×ˢ ball (0:ℂ) a) (I ×ˢ (univ : Set ℂ)) :=
    fun _ h=>⟨h.1,mem_univ _⟩
  have BR : I ×ˢ ball (0:ℂ) a ⊆ I ×ˢ ball (0:ℂ) R :=
    fun _ h=>⟨h.1,ball_subset_ball aR h.2⟩
  have HS : ContDiffOn ℝ ∞ f (I ×ˢ ball (0:ℂ) a) :=
    (HU.mono BR).sub (HP.comp VS.contDiffOn VM)
  have EF (t : ℝ) (T : t∈I) (z : ℂ) (Z : z∈ball (0:ℂ) a) : f (t,-z)=f (t,z) := by
    change u (t,-z)-p (t,(-z)^2)=u (t,z)-p (t,z^2)
    rw [E t T z (ball_subset_ball aR Z),neg_sq]
  have HF (t : ℝ) (T : t∈I) :
      HarmonicOnNhd (fun z=>f (t,z)) (ball (0:ℂ) a) := by
    let u₀ := fun z : ℂ=>u (t,z)
    let p₀ := fun z : ℂ=>p (t,z)
    have MU : MapsTo (fun z : ℂ=>(t,z)) (ball (0:ℂ) R) (I ×ˢ ball (0:ℂ) R) :=
      fun _ z=>⟨T,z⟩
    have DU : ContDiffOn ℝ ∞ u₀ (ball (0:ℂ) R) :=
      HU.comp (contDiff_const.prodMk contDiff_id).contDiffOn MU
    obtain ⟨CP,EP⟩ := HPs t T
    have DP : ContDiff ℝ 2 p₀ := CP.of_le (by simp)
    have PS : ContDiff ℝ 2 (p₀ ∘ pillowSquare) :=
      DP.comp (show ContDiff ℝ 2 (fun z : ℂ=>z^2) from contDiff_id.pow 2)
    have L (z : ℂ) (Z : z∈ball (0:ℂ) a) : Δ (u₀-p₀ ∘ pillowSquare) z=0 := by
      have ZR := ball_subset_ball aR Z
      have Zσ := ball_subset_ball a2σ (square_mem_centered_disk a0.le Z)
      have CU : ContDiffAt ℝ 2 u₀ z := (DU.contDiffAt (isOpen_ball.mem_nhds ZR)).of_le (by simp)
      have Q₀ : Δ u₀ z=(4*Complex.normSq z)*q (t,z^2) := P t T z ZR
      have Q₁ : Δ p₀ (z^2)=q (t,z^2) := EP (z^2) Zσ
      rw [CU.laplacian_sub PS.contDiffAt,Q₀,pillow_square_laplacian_pullback p₀ z DP.contDiffAt,
        Q₁,sub_self]
    intro z Z
    have ZR := ball_subset_ball aR Z
    have CU : ContDiffAt ℝ 2 u₀ z := (DU.contDiffAt (isOpen_ball.mem_nhds ZR)).of_le (by simp)
    change HarmonicAt (u₀-p₀ ∘ pillowSquare) z
    refine ⟨CU.sub PS.contDiffAt,?_⟩
    filter_upwards [isOpen_ball.mem_nhds Z] with y Y
    exact L y Y
  let r := a/2
  let g := timeHarmonicSquareDescendant r f
  obtain ⟨r0,HG,HGs⟩ := actual_joint_even_harmonic_square_germ f I IO a0 HS HF EF
  have ra : r≤a := by dsimp [r]; linarith
  have r2 : r^2≤a^2 := (sq_le_sq₀ r0.le a0.le).2 ra
  let h := fun s : ComplexSpaceTime=>p s+g s
  have BU : I ×ˢ ball (0:ℂ) (r^2) ⊆ I ×ˢ (univ : Set ℂ) := fun _ x=>⟨x.1,mem_univ _⟩
  have Hh : ContDiffOn ℝ ∞ h (I ×ˢ ball (0:ℂ) (r^2)) :=
    (HP.mono BU).add HG
  refine ⟨r,r0,ra.trans aR,r2.trans (a2σ.trans σS),h,Hh,?_,?_⟩
  · intro t T w W
    obtain ⟨CP,EP⟩ := HPs t T
    obtain ⟨GH,_⟩ := HGs t T
    have hG : HarmonicAt (fun y=>g (t,y)) w := GH w W
    have C : ContDiffAt ℝ 2 (fun y=>p (t,y)) w := (CP.of_le (by simp)).contDiffAt
    have B : Δ (fun y=>g (t,y)) w=0 := hG.2.eq_of_nhds
    have A : Δ (fun y=>p (t,y)) w=q (t,w) := EP w (ball_subset_ball (r2.trans a2σ) W)
    change Δ ((fun y=>p (t,y))+(fun y=>g (t,y))) w=q (t,w)
    rw [C.laplacian_add hG.1,A,B,add_zero]
  · intro t T z Z
    obtain ⟨_,BE⟩ := HGs t T
    have L : g (t,z^2)=f (t,z) := BE z Z
    change p (t,z^2)+g (t,z^2)=u (t,z)
    rw [L]
    change p (t,z^2)+(u (t,z)-p (t,z^2))=u (t,z)
    ring

#print axioms actual_joint_branched_poisson_square_descent

end
end SAQG.Full.Gravity.ProductScreen
