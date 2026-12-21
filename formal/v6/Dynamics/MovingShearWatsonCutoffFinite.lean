import Dynamics.MovingShearWatsonCutoffRegular
import Dynamics.MovingShearWatsonCutoffHalfline

/-! A finite right-smooth cutoff supplies the regular remainder and the
entire finite differentiation ladder required in §30, without supplying
an extension of the measured cutoff as an input. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Interval ContDiff
namespace SAQG.Full.Dynamics.Section30.Watson
set_option maxHeartbeats 1100000

theorem cutoff_divided_difference_finite (h : ℝ → ℂ) (K : ℕ)
    (hh : ContDiff ℝ (K+1:ℕ) h) : ContDiff ℝ K (cutoffDividedDifference h) := by
  have hd : ContDiff ℝ K (deriv h) := ContDiff.deriv' (by simpa using hh)
  have hc : ContDiff ℝ K (fun u : ℝ×ℝ => deriv h (u.1*u.2)) :=
    hd.comp (contDiff_fst.mul contDiff_snd)
  exact hc.parametric_intervalIntegral

theorem actual_watson_cutoff_remainder_finite (g : ℝ → ℂ) (K : ℕ)
    (hg : ContDiff ℝ (K+1:ℕ) g) : ContDiff ℝ K (actualWatsonCutoffRemainder g) := by
  have he : ContDiff ℝ (K+1:ℕ) (fun x : ℝ => Real.exp (-x)) :=
    Real.contDiff_exp.comp contDiff_id.neg
  exact cutoff_divided_difference_finite _ K (hg.sub (he.smul contDiff_const))

/-- The positive real expression and the value at zero are genuinely tied
to the same half-line data: no inverse at zero or flatness of g is used. -/
theorem actual_watson_cutoff_remainder_from_right (g : ℝ → ℂ) (K : ℕ)
    (hg : ∀ m : ℕ, ContDiffOn ℝ m g (Ici 0)) :
    ∃ B : ℝ → ℂ, ContDiff ℝ K B ∧
      (∀ x : ℝ, 0≤x → (x:ℂ)*B x = g x-g 0*(Real.exp (-x):ℂ)) ∧
      B 0 = derivWithin (cutoffDampedDifference g) (Ici 0) 0 := by
  obtain ⟨G,hG,hagree⟩ := cutoff_exists_finite_extension_from_right (K+1) g hg
  have hzero : G 0=g 0 := hagree (by simp)
  have h1 : ContDiff ℝ 1 G := hG.of_le (by simp)
  refine ⟨actualWatsonCutoffRemainder G,actual_watson_cutoff_remainder_finite G K hG,?_,?_⟩
  · intro x hx
    rw [actual_watson_cutoff_remainder_relation G h1 x,hagree hx,hzero]
  · rw [actual_watson_cutoff_remainder_at_origin]
    have he : ContDiff ℝ 1 (fun x : ℝ => Real.exp (-x)) := Real.contDiff_exp.comp contDiff_id.neg
    have hd : DifferentiableAt ℝ (cutoffDampedDifference G) 0 := by
      unfold cutoffDampedDifference
      exact (h1.sub (he.smul (contDiff_const (c:=G 0)))).differentiable (by decide) 0
    have hEq : EqOn (cutoffDampedDifference G) (cutoffDampedDifference g) (Ici 0) := by
      intro x hx
      have hxx := hagree hx
      simp only [cutoffDampedDifference,hxx,hzero]
    have hEq0 := derivWithin_congr hEq (hEq (show (0:ℝ)∈Ici 0 by simp))
    rw [← hEq0,hd.derivWithin (uniqueDiffWithinAt_Ici 0)]

theorem watson_smooth_coefficient_finite (q : ℕ→ℝ) (B : ℝ→ℂ) (L : ℕ)
    (hB : ContDiff ℝ L B) : ∀ k m : ℕ, k+m≤L → ContDiff ℝ m (watsonSmoothCoefficient q B k) := by
  intro k
  induction k with
  | zero =>
      intro m hm
      exact hB.of_le (by simpa using hm)
  | succ k ih =>
      intro m hm
      have hp : ContDiff ℝ (m+1:ℕ) (watsonSmoothCoefficient q B k) := ih (m+1) (by omega)
      have ha : ContDiff ℝ m (watsonSmoothCoefficient q B k) := ih m (by omega)
      have hq : ContDiff ℝ m (fun _ : ℝ => q k) := contDiff_const
      have hi : ContDiff ℝ m (fun x : ℝ => x) := contDiff_id
      have hd : ContDiff ℝ m (deriv (watsonSmoothCoefficient q B k)) :=
        ContDiff.deriv' (by simpa using hp)
      exact (hq.smul ha).add (hi.smul hd)

#print axioms cutoff_divided_difference_finite
#print axioms actual_watson_cutoff_remainder_finite
#print axioms actual_watson_cutoff_remainder_from_right
#print axioms watson_smooth_coefficient_finite
end SAQG.Full.Dynamics.Section30.Watson
