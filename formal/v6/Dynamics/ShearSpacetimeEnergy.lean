import Dynamics.ShearMassWave
import Mathlib.Analysis.Calculus.Deriv.Add

/-! §15.3: with the source's common propagation speed normalized to one,
the actual unbounded mass form gives a nonnegative local 3+1-dimensional
energy and a local ordinary divergence law. The hypotheses are regular
space/time derivatives and the wave equation, not a conservation premise.
No arbitrary-data wave existence or nonlinear scattering is claimed. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 580000

abbrev ShearSpace := Fin 3 → ℝ

def shearSpatialAxis (i : Fin 3) : ShearSpace := fun j=>if i=j then 1 else 0

def shearLocalWaveEnergy (P : PositiveShearMeasure)
    (velocity : ShearL2 P) (gradient : Fin 3→ShearL2 P) (Y A : ShearL2 P) : ℝ :=
  (‖velocity‖^2+(∑ i,‖gradient i‖^2)+⟪A,Y⟫_ℝ)/2

def shearLocalWaveFlux (P : PositiveShearMeasure)
    (velocity : ShearL2 P) (gradient : Fin 3→ShearL2 P) (i : Fin 3) : ℝ :=
  -⟪velocity,gradient i⟫_ℝ

/-- The actual local wave energy and flux are conserved for regular
solutions of the common-coordinate wave equation associated to the
closed form. The supplied mixed derivative is a common witness for the
two actual directional derivatives. -/
theorem shear_actual_local_spacetime_energy (P : PositiveShearMeasure) (F : 0<P.mass)
    (Y V A AV : ℝ→ShearSpace→ShearL2 P)
    (G T L : Fin 3→ℝ→ShearSpace→ShearL2 P)
    (H : ∀ t x,(Y t x,A t x)∈shearMassGraph P)
    (DY : ∀ t x,HasDerivAt (fun u=>Y u x) (V t x) t)
    (DA : ∀ t x,HasDerivAt (fun u=>A u x) (AV t x) t)
    (DV : ∀ t x,HasDerivAt (fun u=>V u x) ((∑ i,L i t x)-A t x) t)
    (_GX : ∀ i t x,HasDerivAt (fun u : ℝ=>Y t (x+u•shearSpatialAxis i)) (G i t x) 0)
    (GT : ∀ i t x,HasDerivAt (fun u=>G i u x) (T i t x) t)
    (VX : ∀ i t x,HasDerivAt (fun u : ℝ=>V t (x+u•shearSpatialAxis i)) (T i t x) 0)
    (LX : ∀ i t x,HasDerivAt (fun u : ℝ=>G i t (x+u•shearSpatialAxis i)) (L i t x) 0)
    (t : ℝ) (x : ShearSpace) :
    let E := fun u y=>shearLocalWaveEnergy P (V u y) (fun i=>G i u y) (Y u y) (A u y)
    let J := fun i u y=>shearLocalWaveFlux P (V u y) (fun j=>G j u y) i
    0≤E t x ∧ deriv (fun u=>E u x) t+
      (∑ i,deriv (fun u : ℝ=>J i t (x+u•shearSpatialAxis i)) 0)=0 := by
  intro E J
  have C : IsClosed (shearMassGraph P : Set (ShearL2 P×ShearL2 P)) := by
    rw [←shearMassOperator_graph P]
    exact (shear_mass_operator_self_adjoint P F).isClosed
  have Hv : (V t x,AV t x)∈shearMassGraph P := by
    have D := ((DY t x).prodMk (DA t x)).tendsto_slope
    exact C.mem_of_tendsto D (.of_forall fun u=>by
      rw [slope_def_module]
      exact (shearMassGraph P).smul_mem _ ((shearMassGraph P).sub_mem (H u x) (H t x)))
  have S := shearMassGraph_symmetric P Hv (H t x)
  have Q : HasDerivAt (fun u=>∑ i,‖G i u x‖^2)
      (∑ i,2*⟪G i t x,T i t x⟫_ℝ) t := by
    apply HasDerivAt.fun_sum
    intro i _
    exact (GT i t x).norm_sq
  have HE : HasDerivAt (fun u=>E u x)
      (∑ i,(⟪V t x,L i t x⟫_ℝ+⟪T i t x,G i t x⟫_ℝ)) t := by
    have K := ((((DV t x).norm_sq).add Q).add ((DA t x).inner ℝ (DY t x))).div_const 2
    convert K using 1
    · rfl
    · rw [inner_sub_right,inner_sum,S,real_inner_comm (A t x) (V t x)]
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      have Q' : (∑ i,⟪T i t x,G i t x⟫_ℝ)=(∑ i,⟪G i t x,T i t x⟫_ℝ) :=
        Finset.sum_congr rfl (fun i _=>real_inner_comm _ _)
      rw [Q']
      ring
  have HJ (i : Fin 3) : HasDerivAt (fun u : ℝ=>J i t (x+u•shearSpatialAxis i))
      (-(⟪V t x,L i t x⟫_ℝ+⟪T i t x,G i t x⟫_ℝ)) 0 := by
    change HasDerivAt (-(fun u : ℝ =>
      ⟪V t (x+u•shearSpatialAxis i),G i t (x+u•shearSpatialAxis i)⟫_ℝ))
      (-(⟪V t x,L i t x⟫_ℝ+⟪T i t x,G i t x⟫_ℝ)) 0
    simpa only [zero_smul,add_zero] using ((VX i t x).inner ℝ (LX i t x)).neg
  refine ⟨?_,?_⟩
  · obtain ⟨j,_,HJ⟩ := shearMassGraph_positive_read P (H t x)
    dsimp only [E,shearLocalWaveEnergy]
    rw [HJ]
    exact div_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _=>sq_nonneg _))
      (sq_nonneg _)) (by norm_num)
  · have Jd (i : Fin 3) : deriv (fun u : ℝ=>J i t (x+u•shearSpatialAxis i)) 0 =
        -(⟪V t x,L i t x⟫_ℝ+⟪T i t x,G i t x⟫_ℝ) := (HJ i).deriv
    rw [HE.deriv]
    simp_rw [Jd]
    rw [Finset.sum_neg_distrib,add_neg_cancel]

#print axioms shear_actual_local_spacetime_energy
end
end SAQG.Full.Dynamics
