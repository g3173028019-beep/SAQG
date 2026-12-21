import Foundation.EndpointAxisTranslation

/-! Moving the actual Gaussian reference together with the real finite
dilation axis is one unitary operation on the full planar Hilbert space.
The exact equality is of unbounded graphs, including their domains,
and transports the bounded resolvent for the full spectrum. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 950000
namespace SAQG.Foundation.EndpointComovingSpectrum
open MeasureTheory Set
open AreaHilbert LogPolar PlanarResolvent PlanarSelfAdjoint
open EndpointAxisTranslation
noncomputable section

/-- The squared dilation with true center c and Gaussian reference a
on the physical fixed-area center plane. -/
def axisCanonicalHamiltonianGraph {w : ℝ} (hw : 0<w) (c a : ℝ×ℝ)
    (lam Ec J : ℝ) : Submodule ℂ (PlanarL2×PlanarL2) :=
  perturbGraph
    ((canonicalSquareGraph lam (Ec+J)).comap
      ((planarTranslation (-c)).toLinearEquiv.toLinearMap.prodMap
        (planarTranslation (-c)).toLinearEquiv.toLinearMap))
    (rankPerturbation J (planarPrepared hw a.1 a.2))

theorem planarTranslation_rankPerturbation (a : ℝ×ℝ) (J : ℝ) (Ω f : PlanarL2) :
    rankPerturbation J (planarTranslation a Ω) (planarTranslation a f)=
      planarTranslation a (rankPerturbation J Ω f) := by
  change (-J : ℂ) • (inner ℂ (planarTranslation a Ω) (planarTranslation a f) • planarTranslation a Ω) =
    planarTranslation a ((-J : ℂ) • (inner ℂ Ω f • Ω))
  rw [map_smul,map_smul,(planarTranslation a).inner_map_map]

theorem original_comoving_contact_same_graph {w : ℝ} (hw : 0<w) (c b : ℝ×ℝ)
    (lam Ec J : ℝ) (f g : PlanarL2) :
    (planarTranslation c f,planarTranslation c g)∈axisCanonicalHamiltonianGraph hw c (c+b) lam Ec J ↔
      (f,g)∈canonicalHamiltonianGraph hw b.1 b.2 lam Ec J := by
  rw [axisCanonicalHamiltonianGraph,canonicalHamiltonianGraph,perturbGraph_apply,perturbGraph_apply]
  change
    (planarTranslation (-c) (planarTranslation c f),
      planarTranslation (-c) (planarTranslation c g -
        rankPerturbation J (planarPrepared hw (c+b).1 (c+b).2) (planarTranslation c f))) ∈
        canonicalSquareGraph lam (Ec+J) ↔ _
  rw [←planarTranslation_gaussian hw c b,planarTranslation_rankPerturbation,←map_sub,
    planarTranslation_neg_cancel,planarTranslation_neg_cancel]

theorem original_comoving_axis_ref_graph {w : ℝ} (hw : 0<w) (c b d : ℝ×ℝ)
    (lam Ec J : ℝ) (f g : PlanarL2) :
    (planarTranslation d f,planarTranslation d g)∈
        axisCanonicalHamiltonianGraph hw (d+c) ((d+c)+b) lam Ec J ↔
      (f,g)∈axisCanonicalHamiltonianGraph hw c (c+b) lam Ec J := by
  obtain ⟨f₀,rfl⟩ := (planarTranslation c).surjective f
  obtain ⟨g₀,rfl⟩ := (planarTranslation c).surjective g
  rw [planarTranslation_add,planarTranslation_add,
    original_comoving_contact_same_graph hw (d+c) b,
    original_comoving_contact_same_graph hw c b]

/-- Bounded everywhere-defined inverse on the complete unbounded graph.
The graph spectrum is its complement in the complex spectral parameter. -/
def HasBoundedContactResolvent (G : Submodule ℂ (PlanarL2×PlanarL2)) (z : ℂ) : Prop :=
  ∃ R : PlanarL2→L[ℂ] PlanarL2,∀ f g,(f,g+z • f)∈G ↔ f=R g

def fullContactGraphSpectrum (G : Submodule ℂ (PlanarL2×PlanarL2)) : Set ℂ :=
  {z | ¬HasBoundedContactResolvent G z}

private theorem transport_bounded_resolvent
    (G H : Submodule ℂ (PlanarL2×PlanarL2)) (e : PlanarL2 ≃ₗᵢ[ℂ] PlanarL2)
    (E : ∀ f g,(e f,e g)∈H ↔ (f,g)∈G) (z : ℂ)
    (h : HasBoundedContactResolvent G z) : HasBoundedContactResolvent H z := by
  obtain ⟨R,r⟩ := h
  let e₀ := e.toContinuousLinearEquiv.toContinuousLinearMap
  let e₁ := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let S := e₀.comp (R.comp e₁)
  refine ⟨S,?_⟩
  intro f g
  obtain ⟨f₀,rfl⟩ := e.surjective f
  obtain ⟨g₀,rfl⟩ := e.surjective g
  have hS : S (e g₀)=e (R g₀) := by
    change e (R (e.symm (e g₀)))=_
    rw [e.symm_apply_apply]
  rw [←map_smul,←map_add,E,r,hS,e.injective.eq_iff]

theorem exact_graph_unitary_resolvent_iff
    (G H : Submodule ℂ (PlanarL2×PlanarL2)) (e : PlanarL2 ≃ₗᵢ[ℂ] PlanarL2)
    (E : ∀ f g,(e f,e g)∈H ↔ (f,g)∈G) (z : ℂ) :
    HasBoundedContactResolvent H z ↔ HasBoundedContactResolvent G z := by
  refine ⟨transport_bounded_resolvent H G e.symm (fun f g=>?_ ) z,
    transport_bounded_resolvent G H e E z⟩
  simpa only [e.apply_symm_apply] using (E (e.symm f) (e.symm g)).symm

theorem original_comoving_contact_full_spectrum {w : ℝ} (hw : 0<w) (c b d : ℝ×ℝ)
    (lam Ec J : ℝ) :
    fullContactGraphSpectrum (axisCanonicalHamiltonianGraph hw (d+c) ((d+c)+b) lam Ec J) =
      fullContactGraphSpectrum (axisCanonicalHamiltonianGraph hw c (c+b) lam Ec J) := by
  ext z
  exact not_congr (exact_graph_unitary_resolvent_iff _ _ (planarTranslation d)
    (original_comoving_axis_ref_graph hw c b d lam Ec J) z)

#print axioms planarTranslation_rankPerturbation
#print axioms original_comoving_contact_same_graph
#print axioms original_comoving_axis_ref_graph
#print axioms exact_graph_unitary_resolvent_iff
#print axioms original_comoving_contact_full_spectrum
end
end SAQG.Foundation.EndpointComovingSpectrum
