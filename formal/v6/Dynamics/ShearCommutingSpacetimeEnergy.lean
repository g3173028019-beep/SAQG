import Dynamics.ShearCommutingRealizedDynamics
import Dynamics.ShearSpacetimeEnergy

/-! Specialization of the regular 3+1 wave energy law to the original
all-level commuting measured Hessian. Its exact F>0 and actual graph
are inherited from the explicitly constructed physical energy domain. -/
namespace SAQG.Full.Dynamics
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem actual_commuting_spacetime_energy (m : ι→ℝ) (M x a b δ : ℝ)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b) (D : 0<δ) (MP : ∀ i,δ≤m i) :
    let P := commutingPhysicalShear m M x a b δ M0.le X D MP
    ∀ (Y V AY AV : ℝ→ShearSpace→ShearL2 P)
      (G T L : Fin 3→ℝ→ShearSpace→ShearL2 P),
      (∀ t p,(Y t p,AY t p)∈shearMassGraph P) →
      (∀ t p,HasDerivAt (fun u=>Y u p) (V t p) t) →
      (∀ t p,HasDerivAt (fun u=>AY u p) (AV t p) t) →
      (∀ t p,HasDerivAt (fun u=>V u p) ((∑ i,L i t p)-AY t p) t) →
      (∀ i t p,HasDerivAt (fun u : ℝ=>Y t (p+u•shearSpatialAxis i)) (G i t p) 0) →
      (∀ i t p,HasDerivAt (fun u=>G i u p) (T i t p) t) →
      (∀ i t p,HasDerivAt (fun u : ℝ=>V t (p+u•shearSpatialAxis i)) (T i t p) 0) →
      (∀ i t p,HasDerivAt (fun u : ℝ=>G i t (p+u•shearSpatialAxis i)) (L i t p) 0) →
      ∀ (t : ℝ) (p : ShearSpace),
        let E := fun u y=>shearLocalWaveEnergy P (V u y) (fun i=>G i u y) (Y u y) (AY u y)
        let J := fun i u y=>shearLocalWaveFlux P (V u y) (fun j=>G j u y) i
        0≤E t p ∧ deriv (fun u=>E u p) t+
          (∑ i,deriv (fun u : ℝ=>J i t (p+u•shearSpatialAxis i)) 0)=0 := by
  let P := commutingPhysicalShear m M x a b δ M0.le X D MP
  have h := actual_commuting_realized_closed_positive_dynamics m M x a b δ M0 X A B D MP
  exact shear_actual_local_spacetime_energy P h.1

#print axioms actual_commuting_spacetime_energy
end
end SAQG.Full.Dynamics
