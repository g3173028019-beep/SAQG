import Gravity.Section27RectangularSpectrum

/-! Arbitrary seam-zero smooth unit-square data extend to the flat
two-torus by genuinely locally finite lattice translates. This is a
local Poisson support lemma, not an assumption of periodic regularity. -/
namespace SAQG.Gravity.Section27Fourier
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2200000

def openUnit : Set Plane := {x | ∀ i, 0<x i ∧ x i<1}

def SeamZero (F : Plane→ℝ) : Prop := ∀ x∉openUnit, F x=0

def periodize (F : Plane→ℝ) (x : Plane) : ℝ := ∑' k : Wave, F (x+lattice k)

theorem lattice_add (k j : Wave) : lattice (k+j)=lattice k+lattice j := by
  funext i
  change ((k i+j i:ℤ):ℝ)=(k i:ℝ)+(j i:ℝ)
  push_cast
  rfl

theorem periodize_periodic (F : Plane→ℝ) : LatticePeriodic (periodize F) := by
  intro k x
  unfold periodize
  calc
    _ = ∑' j : Wave, F (x+lattice (k+j)) := by simp only [lattice_add,add_assoc]
    _ = _ := (Equiv.addLeft k).tsum_eq (fun j : Wave=>F (x+lattice j))

private def waveBox (N : ℕ) : Finset Wave :=
  ((Finset.Icc (-(N:ℤ)) (N:ℤ)).product (Finset.Icc (-(N:ℤ)) (N:ℤ))).map
    (finTwoArrowEquiv ℤ).symm.toEmbedding

private theorem mem_waveBox {N : ℕ} {k : Wave}
    (H : ∀ i, -(N:ℤ)≤k i ∧ k i≤N) : k∈waveBox N := by
  apply Finset.mem_map.mpr
  refine ⟨(k 0,k 1),Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (H 0),
    Finset.mem_Icc.mpr (H 1)⟩,?_⟩
  exact (finTwoArrowEquiv ℤ).symm_apply_apply k

private theorem periodize_locally_finset (F : Plane→ℝ) (Z : SeamZero F) (x : Plane) :
    ∃ S : Finset Wave, periodize F =ᶠ[𝓝 x] fun y=>∑ k∈S,F (y+lattice k) := by
  obtain ⟨N,HN⟩ := exists_nat_gt (‖x‖+2)
  refine ⟨waveBox N,?_⟩
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0:ℝ)<1)] with y Y
  unfold periodize
  apply tsum_eq_sum
  intro k K
  apply Z
  intro Q
  have Ynorm : ‖y-x‖<1 := by
    rw [Metric.mem_ball,dist_eq_norm] at Y
    exact Y
  apply K
  apply mem_waveBox
  intro i
  have yx : |(y-x) i|<1 := (norm_le_pi_norm (y-x) i).trans_lt Ynorm
  have bx : |x i|≤‖x‖ := norm_le_pi_norm x i
  have hy : |y i| < 1+‖x‖ := by
    calc
      |y i| = |(y i-x i)+x i| := by rw [sub_add_cancel]
      _ ≤ |y i-x i|+|x i| := abs_add_le _ _
      _ < 1+‖x‖ := add_lt_add_of_lt_of_le yx bx
  have q₀ : (0:ℝ)< y i+(k i:ℝ) := (Q i).1
  have q₁ : y i+(k i:ℝ)<1 := (Q i).2
  have KA : |(k i:ℝ)|<(N:ℝ) := by
    rw [abs_lt]
    obtain ⟨y₁,y₂⟩ := abs_lt.mp hy
    exact ⟨by linarith only [y₂,q₀,HN],by linarith only [y₁,q₁,HN]⟩
  obtain ⟨K₀,K₁⟩ := abs_lt.mp KA
  exact ⟨by exact_mod_cast K₀.le,by exact_mod_cast K₁.le⟩

/-- This regularity is proved from a local finite sum, including
at the seams where choice of fundamental representative jumps. -/
theorem smooth_periodize (F : Plane→ℝ) (Z : SeamZero F) (H : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (periodize F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨S,E⟩ := periodize_locally_finset F Z x
  have L : ContDiff ℝ ∞ (fun y=>∑ k∈S,F (y+lattice k)) := by
    apply ContDiff.sum
    intro k _
    exact H.comp (contDiff_id.add contDiff_const)
  exact L.contDiffAt.congr_of_eventuallyEq E

/-- The periodization equals exactly the original datum throughout the
closed unit square. No other periodic image contributes even on a seam. -/
theorem periodize_eq_on_unitSquare (F : Plane→ℝ) (Z : SeamZero F) :
    EqOn (periodize F) F unitSquare := by
  intro x X
  have H (i : Fin 2) : x i∈Icc (0:ℝ) 1 := X i (mem_univ _)
  unfold periodize
  rw [tsum_eq_single (0:Wave)]
  · have L : lattice 0 = (0:Plane) := by funext i; simp [lattice]
    rw [L,add_zero]
  · intro k K
    apply Z
    intro Q
    obtain ⟨i,I⟩ := Function.ne_iff.mp K
    change k i≠0 at I
    have L : -(1:ℝ)<(k i:ℝ) ∧ (k i:ℝ)<1 := by
      have J : 0 < x i + (k i:ℝ) ∧ x i+(k i:ℝ)<1 := Q i
      exact ⟨by linarith only [J.1,(H i).2],by linarith only [J.2,(H i).1]⟩
    have I₀ : -(1:ℤ)<k i := by exact_mod_cast L.1
    have I₁ : k i<(1:ℤ) := by exact_mod_cast L.2
    exact I (by omega)

theorem periodize_integral_unitSquare (F : Plane→ℝ) (Z : SeamZero F) :
    (∫ x in unitSquare,periodize F x) = ∫ x in unitSquare,F x := by
  have M : MeasurableSet unitSquare :=
    MeasurableSet.pi Set.countable_univ (fun _ _=>measurableSet_Icc)
  exact setIntegral_congr_fun M (periodize_eq_on_unitSquare F Z)

#print axioms periodize_periodic
#print axioms smooth_periodize
#print axioms periodize_eq_on_unitSquare
#print axioms periodize_integral_unitSquare

end
end SAQG.Gravity.Section27Fourier
