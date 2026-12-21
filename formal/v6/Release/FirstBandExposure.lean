import Dynamics.MixedPairMeasure
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Literal first-opening rectangle load pushforward, without an assumed
probability for the sum of the loads. -/
namespace SAQG.Release.FirstBandExposure
open MeasureTheory Set SAQG.Full.Dynamics
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 420000

/-- The actual unnormalized uniform rectangle has summed-load density
`τ` on its lower triangular piece. Dividing by `ab` gives the manuscript
normalized density `τ/(ab)`; here the area is kept in the physical measure. -/
theorem exposure_sum_first_cut (a b d : ℝ) (hda : d ≤ a) (hdb : d ≤ b)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hzero : ∀ t ∉ Ioc (0:ℝ) d, g t = 0) :
    (∫⁻ q, g (q.1+q.2) ∂exposureMeasure a b) =
      ∫⁻ t in Ioc (0:ℝ) d, ENNReal.ofReal t*g t := by
  let V : Measure (ℝ×ℝ) := (volume : Measure ℝ).prod volume
  let rect := (Ioc (0:ℝ) a) ×ˢ (Ioc (0:ℝ) b)
  let h : ℝ×ℝ → ℝ≥0∞ := rect.indicator (fun q => g (q.1+q.2))
  let k : ℝ×ℝ → ℝ≥0∞ :=
    ((fun p : ℝ×ℝ => (p.1,p.2-p.1)) ⁻¹' rect).indicator (fun p => g p.2)
  have hrect : MeasurableSet rect := measurableSet_Ioc.prod measurableSet_Ioc
  have hkm : Measurable k := (hg.comp measurable_snd).indicator
    (hrect.preimage (by fun_prop))
  have heq (q : ℝ×ℝ) : h q = k (q.1,q.1+q.2) := by
    have hQ : q.1+q.2-q.1 = q.2 := by ring
    simp [h,k,Set.indicator,Set.mem_preimage,hQ]
  have hS := (measurePreserving_prod_add (volume : Measure ℝ) volume).lintegral_comp hkm
  calc
    _ = ∫⁻ q, h q ∂V := by
      unfold exposureMeasure h V
      rw [Measure.prod_restrict,← lintegral_indicator hrect]
    _ = ∫⁻ q, k (q.1,q.1+q.2) ∂V := lintegral_congr heq
    _ = ∫⁻ p, k p ∂V := hS
    _ = ∫⁻ t : ℝ, ∫⁻ u : ℝ, k (u,t) := lintegral_prod_symm k hkm.aemeasurable
    _ = _ := by
      rw [← lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ Ioc (0:ℝ) d
      · rw [indicator_of_mem ht]
        have hSlice (u : ℝ) : k (u,t) = (Ioo (0:ℝ) t).indicator (fun _ => g t) u := by
          have hI : (u,t-u) ∈ rect ↔ u ∈ Ioo (0:ℝ) t := by
            constructor
            · rintro ⟨hu,hv⟩
              exact ⟨hu.1,by linarith [hv.1]⟩
            · intro hu
              exact ⟨⟨hu.1,hu.2.le.trans (ht.2.trans hda)⟩,
                ⟨by linarith [hu.2],by linarith [hu.1,ht.2,hdb]⟩⟩
          simp [k,Set.indicator,Set.mem_preimage,hI]
        simp_rw [hSlice]
        rw [lintegral_indicator measurableSet_Ioo,lintegral_const,
          Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,mul_comm]
      · rw [indicator_of_notMem ht]
        have hK (u : ℝ) : k (u,t) = 0 := by simp [k,hzero t ht]
        simp_rw [hK,lintegral_zero]

#print axioms exposure_sum_first_cut

end
end SAQG.Release.FirstBandExposure
