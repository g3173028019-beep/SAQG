import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! The original reciprocal spring-in-series test, at the same
propagating pole and through the exact uniform quadratic correction. -/
noncomputable section
open Filter Topology
namespace SAQG.Full.Dynamics

def ringSeriesSpring (κ I : ℝ) (F : ℝ → ℝ) (z : ℝ) :=
  (κ+I*z)*(z*F z)/(κ+I*z+z*F z)

theorem ring_series_spring_defect (κ I : ℝ) (F : ℝ → ℝ) (z : ℝ)
    (hd : κ+I*z+z*F z ≠ 0) :
    ringSeriesSpring κ I F z - z*F z =
      z^2 * (-(F z)^2/(κ+I*z+z*F z)) := by
  unfold ringSeriesSpring
  field_simp
  ring

theorem ring_series_spring_slope_and_correction (κ I : ℝ) (hκ : 0 < κ)
    (F : ℝ → ℝ) (hF : ContinuousAt F 0) :
    HasDerivAt (ringSeriesSpring κ I F) (F 0) 0 ∧
      Tendsto (fun z => (ringSeriesSpring κ I F z - z*F z)/z^2)
        (𝓝[≠] 0) (𝓝 (-(F 0)^2/κ)) := by
  have hc : ContinuousAt (fun z => κ+I*z+z*F z) 0 := by fun_prop
  have hn : (fun z => κ+I*z+z*F z) 0 ≠ 0 := by simpa using hκ.ne'
  have hc' : ContinuousAt (fun z => (κ+I*z)*F z/(κ+I*z+z*F z)) 0 := by
    apply ContinuousAt.div _ hc hn
    fun_prop
  have hs : HasDerivAt (fun z => z*((κ+I*z)*F z/(κ+I*z+z*F z)))
      ((κ+I*0)*F 0/(κ+I*0+0*F 0)) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have HT := hc'.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    apply HT.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z ≠ 0 := by simpa using hz
    rw [slope_def_field]
    simp [hz']
  constructor
  · have hval : (κ+I*0)*F 0/(κ+I*0+0*F 0) = F 0 := by simp [hκ.ne']
    rw [hval] at hs
    convert hs using 1
    unfold ringSeriesSpring
    funext z
    ring
  · have hm : ContinuousAt (fun z => -(F z)^2/(κ+I*z+z*F z)) 0 := by
      apply ContinuousAt.div _ hc hn
      fun_prop
    have H := hm.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    simp only [mul_zero,zero_mul,add_zero] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin, (hc.tendsto.eventually_ne hn).filter_mono nhdsWithin_le_nhds]
      with z hz hd
    have hz' : z ≠ 0 := by simpa using hz
    rw [ring_series_spring_defect κ I F z hd]
    field_simp

#print axioms ring_series_spring_defect
#print axioms ring_series_spring_slope_and_correction
end SAQG.Full.Dynamics
