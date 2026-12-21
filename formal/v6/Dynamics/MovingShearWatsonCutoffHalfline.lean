import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Tactic.Abel

/-! Intrinsic one-sided smoothness is sufficient for the Watson cutoff.
We manufacture a finite extension only to apply ordinary real-variable
parametric integration. No transverse data are assumed for x<0. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Interval ContDiff
namespace SAQG.Full.Dynamics.Section30.Watson
set_option maxHeartbeats 1000000

/-- The true one-sided derivative integrates back to the same function
on the positive halfline, including the endpoint. -/
theorem cutoff_right_primitive_exact (g : ℝ → ℂ)
    (hg : ContDiffOn ℝ 1 g (Ici 0)) (x : ℝ) (hx : 0≤x) :
    (∫ t in (0:ℝ)..x, derivWithin g (Ici 0) t) = g x-g 0 := by
  calc
    _ = ∫ t in (0:ℝ)..x, deriv g t := by
      apply intervalIntegral.integral_congr_Ioo_of_le hx
      intro t ht
      exact derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)
    _ = _ := intervalIntegral.integral_deriv_of_contDiffOn_Icc
      (hg.mono (fun _ ht => ht.1)) hx

/-- Every fixed finite jet of a right-smooth function has a genuine global
representative. The proof differentiates within the halfline, extends
only the top jet by clamping, and then uses genuine primitives with the
measured value at zero. There is no assumption regarding the given
g outside the halfline and no ambient C∞ extension is asserted. -/
theorem cutoff_exists_finite_extension_from_right (M : ℕ) (g : ℝ → ℂ)
    (hg : ∀ m : ℕ, ContDiffOn ℝ m g (Ici 0)) :
    ∃ G : ℝ → ℂ, ContDiff ℝ M G ∧ EqOn G g (Ici 0) := by
  induction M generalizing g with
  | zero =>
      let G := fun x => g (max x 0)
      refine ⟨G, ?_, ?_⟩
      · have h := (hg 0).continuousOn.comp_continuous
          (continuous_id.max continuous_const) (fun x => le_max_right x 0)
        exact contDiff_zero.mpr h
      · intro x hx
        change g (max x 0)=g x
        rw [max_eq_left hx]
  | succ M ih =>
      let d := derivWithin g (Ici (0:ℝ))
      have hd (m : ℕ) : ContDiffOn ℝ m d (Ici 0) := by
        apply (hg (m+1)).derivWithin (uniqueDiffOn_Ici 0)
        simp
      obtain ⟨D,hD,hAgree⟩ := ih d hd
      let G := fun x : ℝ => g 0+∫ t in (0:ℝ)..x, D t
      have hG (x : ℝ) : HasDerivAt G (D x) x := by
        exact (intervalIntegral.integral_hasDerivAt_right
          (hD.continuous.intervalIntegrable 0 x)
          hD.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
          hD.continuous.continuousAt).const_add (g 0)
      refine ⟨G, ?_, ?_⟩
      · have he : deriv G=D := funext (fun x => (hG x).deriv)
        have ht : ContDiff ℝ ((M:ℕ∞ω)+1) G := by
          refine contDiff_succ_iff_deriv.mpr
            ⟨fun x => (hG x).differentiableAt,by simp,?_⟩
          rwa [he]
        simpa using ht
      · intro x hx
        have hx' : 0≤x := hx
        have hInt : (∫ t in (0:ℝ)..x, D t)=∫ t in (0:ℝ)..x, d t := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hx'] at ht
          exact hAgree ht.1
        change g 0+(∫ t in (0:ℝ)..x, D t)=g x
        rw [hInt,cutoff_right_primitive_exact g (by exact hg 1) x hx']
        abel

#print axioms cutoff_right_primitive_exact
#print axioms cutoff_exists_finite_extension_from_right
end SAQG.Full.Dynamics.Section30.Watson
