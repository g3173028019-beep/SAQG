import Release.FirstBandProfile
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The actual first-window weighted density is locally Lipschitz
across its opening when represented as zero on the forbidden side. -/
namespace SAQG.Release.ClosedFirstBandProfile
open Set MeasureTheory
open scoped NNReal
noncomputable section
set_option maxHeartbeats 850000

private theorem locally_bounded_product {f g : ℝ → ℝ} {l r : ℝ} {A B : ℝ≥0}
    (hf : LipschitzOnWith A f (Icc l r)) (hg : LipschitzOnWith B g (Icc l r)) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun s => f s*g s) (Icc l r) := by
  obtain ⟨F,hF⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨G,hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  let F' := max F 0
  let G' := max G 0
  let L := G'*(A:ℝ)+F'*(B:ℝ)
  have hF' : 0 ≤ F' := le_max_right _ _
  have hG' : 0 ≤ G' := le_max_right _ _
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨⟨L,hL⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro s hs t ht
  simp only [Real.dist_eq]
  have h₁ : |f s-f t| ≤ (A:ℝ)*|s-t| := by simpa only [Real.dist_eq] using hf.dist_le_mul s hs t ht
  have h₂ : |g s-g t| ≤ (B:ℝ)*|s-t| := by simpa only [Real.dist_eq] using hg.dist_le_mul s hs t ht
  have h₃ : |f t| ≤ F' := (by simpa only [Real.norm_eq_abs] using hF t ht : |f t| ≤ F).trans (le_max_left _ _)
  have h₄ : |g s| ≤ G' := (by simpa only [Real.norm_eq_abs] using hG s hs : |g s| ≤ G).trans (le_max_left _ _)
  rw [show f s*g s-f t*g t = (f s-f t)*g s+f t*(g s-g t) by ring]
  calc
    _ ≤ |(f s-f t)*g s|+|f t*(g s-g t)| := abs_add_le _ _
    _ ≤ (A:ℝ)*|s-t| * G'+ F'*((B:ℝ)*|s-t|) := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul h₁ h₄ (abs_nonneg _) (by positivity))
        (mul_le_mul h₃ h₂ (abs_nonneg _) hF')
    _ = _ := by
      change (A:ℝ)*|s-t| * G'+F'*((B:ℝ)*|s-t|) = L*|s-t|
      unfold L
      ring

theorem profile_weight_zero_below (R : ℝ → ℝ) (lo y : ℝ) (hy : y ≤ lo) :
    FirstBandProfile.weight R lo y = 0 := by
  unfold FirstBandProfile.weight
  rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hy),mul_zero,zero_div,zero_mul]

private theorem real_three_halves (z : ℝ) (hz : 0 ≤ z) :
    z * Real.sqrt z = z ^ (3/2:ℝ) := by
  calc
    _ = z ^ (1:ℝ) * z ^ (1/2:ℝ) := by rw [Real.rpow_one,Real.sqrt_eq_rpow]
    _ = z ^ ((1:ℝ)+1/2) := (Real.rpow_add_of_nonneg hz (by norm_num) (by norm_num)).symm
    _ = _ := by norm_num

private theorem weight_lipschitz_closed_right (R : ℝ → ℝ) (hR : Measurable R)
    (lo hi : ℝ) (hLo : 0 < lo) (C : ℝ≥0)
    (hC : LipschitzOnWith C R (Icc (0:ℝ) ((hi-lo)/4))) :
    ∃ L : ℝ≥0, LipschitzOnWith L (FirstBandProfile.weight R lo) (Icc lo hi) := by
  let b := fun y : ℝ => Real.sqrt y*(y-lo)^(3/2:ℝ)/(8*y)
  let A := fun y : ℝ => FirstBandProfile.average R (y-lo)
  have hB₁ : ContDiffOn ℝ 1 b (Icc lo hi) := by
    intro y hy
    have hy' := hLo.trans_le hy.1
    have hT : ContDiffAt ℝ 1 (fun y : ℝ => y-lo) y := contDiffAt_id.sub contDiffAt_const
    have hE : ContDiffAt ℝ 1 (fun y : ℝ => (y-lo)^(3/2:ℝ)) y :=
      hT.rpow_const_of_le (by norm_num)
    have hN := (Real.contDiffAt_sqrt (n:=1) hy'.ne').mul hE
    exact (hN.div (contDiffAt_const.mul contDiffAt_id) (by positivity : 8*y ≠ 0)).contDiffWithinAt
  obtain ⟨L,hL⟩ := hB₁.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hId : LipschitzOnWith 1 (fun y : ℝ => y-lo) (Icc lo hi) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s _ t _
    simp [Real.dist_eq]
  have hMap : MapsTo (fun y : ℝ => y-lo) (Icc lo hi) (Icc 0 (hi-lo)) := fun v hv =>
    ⟨sub_nonneg.mpr hv.1,sub_le_sub_right hv.2 _⟩
  have hA : LipschitzOnWith (C/3*1) A (Icc lo hi) :=
    (FirstBandProfile.average_lipschitz R hR (hi-lo) C hC).comp hId hMap
  obtain ⟨K,hK⟩ := locally_bounded_product hL hA
  have hEq (y : ℝ) (hy : lo ≤ y) : b y*A y = FirstBandProfile.weight R lo y := by
    unfold b A FirstBandProfile.weight
    rw [← real_three_halves (y-lo) (sub_nonneg.mpr hy),mul_assoc (Real.sqrt y)]
  refine ⟨K,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy z hz
  simpa only [hEq y hy.1,hEq z hz.1] using hK.dist_le_mul y hy z hz

/-- The genuine Abel weighted cut profile extends by zero across the
opening, is still locally Lipschitz, and does not require a derivative
of the measured profile at the singular physical threshold. -/
theorem profile_weight_lipschitz_across (R : ℝ → ℝ) (hR : Measurable R)
    (l lo hi : ℝ) (hLo : 0 < lo) (hB : lo < hi) (C : ℝ≥0)
    (hC : LipschitzOnWith C R (Icc (0:ℝ) ((hi-lo)/4))) :
    ∃ L : ℝ≥0, LipschitzOnWith L (FirstBandProfile.weight R lo) (Icc l hi) := by
  let w := FirstBandProfile.weight R lo
  obtain ⟨L,hL⟩ := weight_lipschitz_closed_right R hR lo hi hLo C hC
  have hW0 : w lo = 0 := profile_weight_zero_below R lo lo le_rfl
  have hCross (y z : ℝ) (hy : y ∈ Icc lo hi) (hz : z ≤ lo) :
      dist (w y) (w z) ≤ (L:ℝ)*dist y z := by
    have hLip := hL.dist_le_mul y hy lo ⟨le_rfl,hB.le⟩
    change dist (w y) (w lo) ≤ _ at hLip
    rw [hW0] at hLip
    have hZ : w z = 0 := profile_weight_zero_below R lo z hz
    rw [hZ]
    apply hLip.trans
    apply mul_le_mul_of_nonneg_left _ L.2
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hy.1),
      abs_of_nonneg (sub_nonneg.mpr (hz.trans hy.1))]
    linarith
  refine ⟨L,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy z hz
  by_cases hY : lo ≤ y
  · by_cases hZ : lo ≤ z
    · exact hL.dist_le_mul y ⟨hY,hy.2⟩ z ⟨hZ,hz.2⟩
    · exact hCross y z ⟨hY,hy.2⟩ (le_of_not_ge hZ)
  · by_cases hZ : lo ≤ z
    · rw [dist_comm (w y),dist_comm y]
      exact hCross z y ⟨hZ,hz.2⟩ (le_of_not_ge hY)
    · change dist (w y) (w z) ≤ _
      rw [show w y=0 from profile_weight_zero_below R lo y (le_of_not_ge hY),
        show w z=0 from profile_weight_zero_below R lo z (le_of_not_ge hZ),dist_self]
      positivity

#print axioms profile_weight_lipschitz_across

end
end SAQG.Release.ClosedFirstBandProfile
