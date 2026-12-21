import Dynamics.ShearMassOperator
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! §15.3: positive conserved energy of any regular Fourier-mode solution
at the common speed. The time derivative stays in the actual closed operator graph.
Existence of PDE solutions on the entire spacetime is a distinct claim not assumed here. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 460000

private theorem shear_massGraph_closed (P : PositiveShearMeasure) (F : 0<P.mass) :
    IsClosed (shearMassGraph P : Set (ShearL2 P×ShearL2 P)) := by
  rw [←shearMassOperator_graph P]
  exact (shear_mass_operator_self_adjoint P F).isClosed

private theorem shear_graph_derivative (P : PositiveShearMeasure) (F : 0<P.mass)
    (Y A : ℝ→ShearL2 P) (H : ∀ t,(Y t,A t)∈shearMassGraph P)
    (t : ℝ) (Y' A' : ShearL2 P) (DY : HasDerivAt Y Y' t) (DA : HasDerivAt A A' t) :
    (Y',A')∈shearMassGraph P := by
  have L := (DY.prodMk DA).tendsto_slope
  exact (shear_massGraph_closed P F).mem_of_tendsto L
    (Eventually.of_forall (fun u => by
      rw [slope_def_module]
      exact (shearMassGraph P).smul_mem _ ((shearMassGraph P).sub_mem (H u) (H t))))

def shearPhysicalModeEnergy (P : PositiveShearMeasure) (z : ℝ)
    (Y V A : ℝ→ShearL2 P) (t : ℝ) : ℝ :=
  (‖V t‖^2+z*‖Y t‖^2+⟪A t,Y t⟫_ℝ)/2

theorem shear_regular_mode_energy_nonneg_and_constant (P : PositiveShearMeasure) (F : 0<P.mass)
    (z : ℝ) (Z : 0≤z) (Y V A AV : ℝ→ShearL2 P)
    (H : ∀ t,(Y t,A t)∈shearMassGraph P)
    (DY : ∀ t, HasDerivAt Y (V t) t)
    (DV : ∀ t, HasDerivAt V (-(A t)-z•Y t) t)
    (DA : ∀ t, HasDerivAt A (AV t) t) :
    (∀ t,0≤shearPhysicalModeEnergy P z Y V A t) ∧
      ∀ t, shearPhysicalModeEnergy P z Y V A t=shearPhysicalModeEnergy P z Y V A 0 := by
  have DD (t : ℝ) : HasDerivAt (shearPhysicalModeEnergy P z Y V A) 0 t := by
    have G := shear_graph_derivative P F Y A H t (V t) (AV t) (DY t) (DA t)
    have S := shearMassGraph_symmetric P G (H t)
    have K := ((((DV t).norm_sq).add ((DY t).norm_sq.const_mul z)).add
      ((DA t).inner ℝ (DY t))).div_const 2
    convert K using 1
    · rfl
    · rw [inner_sub_right,inner_neg_right,real_inner_smul_right,S,real_inner_comm (A t) (V t),
        real_inner_comm (Y t) (V t)]
      ring
  refine ⟨fun t => ?_,fun t => ?_⟩
  · obtain ⟨u,_,U⟩ := shearMassGraph_positive_read P (H t)
    unfold shearPhysicalModeEnergy
    rw [U]
    positivity
  · let f := shearPhysicalModeEnergy P z Y V A
    have K {a b : ℝ} (le : a≤b) : f b=f a := by
      apply constant_of_has_deriv_right_zero
        (fun x _ => (DD x).continuousAt.continuousWithinAt)
        (fun x _ => (DD x).hasDerivWithinAt)
      exact ⟨le,le_rfl⟩
    rcases le_total t 0 with Ht|Ht
    · exact (K Ht).symm
    · exact K Ht

#print axioms shear_regular_mode_energy_nonneg_and_constant
end
end SAQG.Full.Dynamics
