import Quantum.SharedCharge
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! §7 four true outward face vectors, with nondegenerate rank three:
the two closures have the same one-dimensional kernel. Sharing a
positive measured area and charge transports the common ratio. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open Function Set Module
namespace SAQG.Quantum.Section07

def tetraFaceResultant (n : Fin 4→(Fin 3→ℝ)) :
    (Fin 4→ℝ)→ₗ[ℝ](Fin 3→ℝ) where
  toFun p := ∑ i,p i • n i
  map_add' p q := by
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a p := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,Finset.smul_sum]

theorem original_tetra_facet_normal_rank_three (n : Fin 4→(Fin 3→ℝ))
    (hN : Submodule.span ℝ (Set.range n)=⊤) :
    LinearMap.range (tetraFaceResultant n)=⊤ := by
  apply top_unique
  rw [←hN,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  refine ⟨fun j=>if j=i then (1:ℝ) else 0,?_⟩
  change (∑ j,(if j=i then (1:ℝ) else 0) • n j)=n i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [ite_eq_right hj,zero_smul]
  · intro h
    exact False.elim (h (Finset.mem_univ i))

theorem original_tetra_shared_specific_charge (n : Fin 4→(Fin 3→ℝ)) (A P : Fin 4→ℝ)
    (hN : Submodule.span ℝ (Set.range n)=⊤) (hA : ∀ i,0<A i)
    (hcA : ∑ i,A i • n i=0) (hcP : ∑ i,P i • n i=0) :
    ∃! p : ℝ, ∀ i,P i=p*A i := by
  let L := tetraFaceResultant n
  have hAker : A∈LinearMap.ker L := hcA
  have hPker : P∈LinearMap.ker L := hcP
  have hA0 : A≠0 := by
    intro h
    exact (hA 0).ne' (congrFun h 0)
  have hdim : Module.finrank ℝ (LinearMap.ker L)=1 := by
    have h := L.finrank_range_add_finrank_ker
    rw [show L.range=⊤ from original_tetra_facet_normal_rank_three n hN,finrank_top] at h
    simp at h
    omega
  have hspan : Submodule.span ℝ ({A} : Set (Fin 4→ℝ))=LinearMap.ker L := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_)
    · rw [hdim,finrank_span_singleton hA0]
    · exact singleton_subset_iff.mpr hAker
  obtain ⟨p,hp⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ hPker)
  have hp' (i : Fin 4) : P i=p*A i := (congrFun hp i).symm
  refine ⟨p,hp',?_⟩
  intro q hq
  exact mul_right_cancel₀ (hA 0).ne' ((hq 0).symm.trans (hp' 0))

theorem original_same_face_propagates_specific_charge
    {N : Type*} (edge : N→N→Prop) (p : N→ℝ)
    (hConn : ∀ i j, Relation.ReflTransGen edge i j)
    (hShared : ∀ i j,edge i j → ∃ A>0, p i*A=p j*A) (i j : N) :
    p i=p j := by
  induction hConn i j with
  | refl => rfl
  | @tail a b _ hab hpath =>
    obtain ⟨A,hA,h⟩ := hShared a b hab
    exact hpath.trans (mul_right_cancel₀ hA.ne' h)

#print axioms original_tetra_facet_normal_rank_three
#print axioms original_tetra_shared_specific_charge
#print axioms original_same_face_propagates_specific_charge
end SAQG.Quantum.Section07
