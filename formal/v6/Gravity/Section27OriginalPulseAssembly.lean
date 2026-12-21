import Gravity.Section27ActualPulsePillowTransport
import Gravity.Section27MaterialCurvatureMeasure
import Gravity.Section27Material
import Gravity.Section27CoreScale
import Gravity.Section27ResolvedSpecimen

/-! §27, pinned 45f0de4, long manuscript 7477–7564.
One arbitrary admissible, measured pulse on the original fixed quiet
screen, one actual jointly smooth contrast height, a positive local
area development from rest, and the literal full tensor in every chart.
The constitutive material law and domain of the effective action are
physical inputs; neither microscopic confinement nor passage through a
caustic is inferred. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace SAQG.Full.Gravity.ProductScreen

/-- Existence and original physical tensor in one theorem: the classical
contrast is constructed, not required of the user. P is the prescribed
continuous measured source jointly smooth in the literal native charts
on I. The interval contains the requested rest time and is explicitly
restricted to the actual pre-caustic development. -/
theorem original_actual_prescribed_pulse_same_screen_full_tensor
    (I : Set ℝ) (Io : IsOpen I) (F u₀ : ℝ) (Fpos : 0<F) (uI : u₀∈I)
    (P : ActualPulseOnScreen) (Pc : Continuous P) (Ps : ActualTimeNativeSmooth I P) :
    ∃ H : ActualPulseOnScreen,
      ActualGeneralPhysicalPoisson I F P H ∧ ActualJointQuietCartesianContrast I F P H ∧
      ∃ d>0,d≤1 ∧
        let J := I ∩ Ioo (u₀-d) (u₀+d)
        u₀∈J ∧ ∃ A : ℝ→ℝ, ContDiffOn ℝ 2 A J ∧ A u₀=1 ∧ deriv A u₀=0 ∧
          (∀ u∈J,(1/2≤A u ∧ A u≤3/2 ∧ |deriv A u|≤1/2) ∧
            -4*F*A u*deriv (deriv A) u=actualMeasuredPulseMean P u) ∧
          ∀ u∈J,∀ r j,∀ z∈actualConformalParameterDomain j,
            Nonempty (ActualOriginalPulseTensorAt j F P H A u r z) := by
  obtain ⟨H,hH⟩ := original_actual_general_same_screen_joint_pde F P I Io Ps
  have C := actual_physical_poisson_is_original_cartesian I F Fpos P H hH
  exact ⟨H,hH,C,original_actual_quiet_pulse_develops_from_rest I Io F u₀ Fpos uI P H Pc C⟩

/-- A second actual classical height with the same prescribed pulse is
only a change of axial coordinate, including on merely local physical time. -/
theorem original_actual_physical_pulse_axial_gauge
    (I : Set ℝ) (Io : IsOpen I) (Ic : OrdConnected I)
    (F : ℝ) (Fpos : 0<F) (P U V : ActualPulseOnScreen) (Pc : Continuous P)
    (hU : ActualGeneralPhysicalPoisson I F P U) (hV : ActualGeneralPhysicalPoisson I F P V)
    (p₀ : FourCoreScreen) (a : ℝ) (ha : a∈I) :
    let δ := fun t=>U (t,p₀)-V (t,p₀)
    let shiftR := fun t=>∫ x in a..t,δ x/2
    (∀ t∈I,∀ p,U (t,p)=V (t,p)+δ t) ∧
    (∀ t∈I,HasDerivAt shiftR (δ t/2) t) ∧
    ∀ t∈I,∀ p du dr,-2*du*(dr+(δ t/2)*du)+U (t,p)*du^2=-2*du*dr+V (t,p)*du^2 :=
  original_actual_joint_contrast_axial_gauge_local I Io Ic F Fpos P U V Pc
    (actual_physical_poisson_is_original_cartesian I F Fpos P U hU)
    (actual_physical_poisson_is_original_cartesian I F Fpos P V hV) p₀ a ha

#print axioms original_actual_prescribed_pulse_same_screen_full_tensor
#print axioms original_actual_physical_pulse_axial_gauge
#print axioms actual_axial_material_first_variation
#print axioms actual_axial_height_force_zero
#print axioms physical_deficit_from_measured_fixed_material
#print axioms physical_total_copy_count
#print axioms critical_unit_and_four_subcritical_caps
#print axioms original_double_rectangle_is_sphere
#print axioms original_rectangle_edge_and_vertex_angles
#print axioms actual_core_gaussian_density
#print axioms actual_core_radial_deficit
#print axioms original_four_core_material_curvature_balance
#print axioms actual_full_specimen_curvature_measure_mass
#print axioms actual_rigid_closed_no_positive_solution
#print axioms original_actual_general_same_screen_joint_pde
#print axioms original_actual_developed_pulse_slope_memory
#print axioms original_actual_post_pulse_slope_unchanged
#print axioms original_absolute_focusing
end SAQG.Full.Gravity.ProductScreen
