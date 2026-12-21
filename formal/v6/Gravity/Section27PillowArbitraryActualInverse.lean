import Gravity.Section27PillowJointSquareRegular
import Gravity.Section27PillowGlobalQuietArea

/-! Discharges the exact geometric measure premise and joins the full
general normalized Fourier inverse to one actual continuous physical
space-time scalar. The physical chart PDE is proved in separate
native-coordinate modules. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1050000
local instance pillowGeneralMeasure : MeasurableSpace FourCoreScreen := borel FourCoreScreen

theorem original_actual_pillow_all_integrable_unit_square :
    ActualPillowMeasuredAreaTransfer := by
  intro f H
  let g := fun x=>actualPillowWeightPlane x*f (actualPillowPhysicalCover (wrap x))
  have P : LatticePeriodic g := by
    intro k x
    unfold g
    rw [pillow_wrap_add_lattice,actual_pillow_weight_plane_periodic]
  have B : descend g=(fun z=>actualPillowTorusQuietWeight z*f (actualPillowPhysicalCover z)) := by
    funext z
    obtain ⟨x,rfl⟩ := wrap_surjective z
    rw [descend_wrap g P,actual_pillow_global_weight_wrap]
    rfl
  change (∫ x in unitSquare,g x)=_
  rw [←meanReal_eq_unitSquare g P,meanReal,B]
  exact original_actual_pillow_global_weighted_haar_integral f H

theorem original_arbitrary_measured_source_one_physical_inverse
    (F : ℝ) (P : ℝ×FourCoreScreen→ℝ) (I : Set ℝ) (IO : IsOpen I)
    (S : ActualTimeNativeSmooth I P) :
    ∃ U : SpaceTime→ℝ, ∃ H : ℝ×FourCoreScreen→ℝ,
      ContDiffOn ℝ ∞ U (I ×ˢ (univ : Set Plane)) ∧ ContinuousOn H (I ×ˢ univ) ∧
      ∀ t∈I, LatticePeriodic (fun x=>U (t,x)) ∧ ContDiff ℝ ∞ (fun x=>U (t,x)) ∧
        Function.Even (fun x=>U (t,x)) ∧
        (∀ x, H (t,actualPillowPhysicalCover (wrap x))=U (t,x)) ∧
        ∀ x, rectangularLap pillowPeriods (fun y=>U (t,y)) x=actualGeneralPillowRHS F P (t,x) := by
  obtain ⟨U,C,J⟩ := actual_arbitrary_measure_same_screen_even_fourier
    original_actual_pillow_all_integrable_unit_square F P I IO S
  refine ⟨U,actualTimePhysicalDescendant U,C,?_,?_⟩
  · exact actual_time_physical_descendant_continuous U I IO C.continuousOn
      (fun t T=>(J t T).1) (fun t T=>(J t T).2.2.1)
  · intro t T
    have ⟨L,S,E,G⟩ := J t T
    exact ⟨L,S,E,actual_time_physical_descendant_readback U t L E,G⟩

#print axioms original_actual_pillow_all_integrable_unit_square
#print axioms original_arbitrary_measured_source_one_physical_inverse
end
end SAQG.Full.Gravity.ProductScreen

