import Causal.ActualRegisteredPairPath

/-! The two complementary marked facet labels are precisely the last
two entries of the hinge frame, in one of its two orders. This does not
make a choice of common sign on different cells. -/
namespace SAQG.Causal.FacetTransport
open Matrix Filter
open scoped Matrix Topology BigOperators
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_registered_pair_orders (s : Bool×Fin 3) (h : AllRegisteredHinge) (i j : Fin 5)
    (hc : h∈cellMatchingHinges s i j)
    (π : Equiv.Perm (Fin 5)) (E : ∀ k, registeredHingeFrame h s k=registeredCellFrame s (π k)) :
    (i=π 3 ∧ j=π 4) ∨ (i=π 4 ∧ j=π 3) := by
  obtain ⟨Hc,Hij⟩ := Finset.mem_filter.mp hc
  obtain ⟨neq,hi,hj⟩ := Hij
  have first (k : Fin 3) : registeredHingeFrame h s k.castSucc.castSucc∈(allRegisteredHinge h).vertices := by
    rw [← (actual_registered_hinge_frame_labels s h Hc).2.2]
    exact Finset.mem_image.2 ⟨k,Finset.mem_univ _,rfl⟩
  have pick (a : Fin 5) (ha : registeredCellFrame s a∉(allRegisteredHinge h).vertices) :
      a=π 3 ∨ a=π 4 := by
    obtain ⟨k,rfl⟩ := π.surjective a
    fin_cases k
    · exact False.elim (ha ((E 0) ▸ first 0))
    · exact False.elim (ha ((E 1) ▸ first 1))
    · exact False.elim (ha ((E 2) ▸ first 2))
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases pick i hi with ia | ib <;> rcases pick j hj with ja | jb
  · exact False.elim (neq (ia.trans ja.symm))
  · exact Or.inl ⟨ia,jb⟩
  · exact Or.inr ⟨ib,ja⟩
  · exact False.elim (neq (ib.trans jb.symm))

theorem registered_cell_gram_symm (d : NorthLengthVariation) (s : Bool×Fin 3) :
    (registeredCellEdgeGram d s)ᵀ=registeredCellEdgeGram d s := by
  exact marked_gram_is_symmetric
    (fun a b : Fin 5 => referenceVaried d (registeredCellFrame s a) (registeredCellFrame s b))
    (fun _ _ => referenceLength_symm _ _ _)

theorem actual_cell_conormal_gram_symmetric (d : NorthLengthVariation) (s : Bool×Fin 3)
    (i j : Fin 5) :
    barycentricConormalGram (registeredCellEdgeGram d s) i j =
      barycentricConormalGram (registeredCellEdgeGram d s) j i := by
  let G := registeredCellEdgeGram d s
  let B := barycentricCoefficientMatrix
  have gs : Gᵀ=G := registered_cell_gram_symm d s
  have h : (B*G⁻¹*Bᵀ)ᵀ=B*G⁻¹*Bᵀ := by
    rw [transpose_mul,transpose_mul,transpose_transpose,transpose_nonsing_inv,gs]
    simp only [Matrix.mul_assoc]
  rw [barycentric_matrix_form,barycentric_matrix_form]
  exact (congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M i j) h).symm

theorem canonical_gram_turn_swap_rays (u v g : ℝ) :
    canonicalGramTurn u v g=canonicalGramTurn v u g := by
  unfold canonicalGramTurn GramSignedTurn
  rw [mul_comm u v,mul_comm (√u) (√v)]

theorem actual_pole_pair_match_swap (d : NorthLengthVariation) (s : Bool×Fin 3)
    (U V C : ℝ→ℝ) (i j : Fin 5) (t : ℝ)
    (H : ActualConormalPairMatch (registeredCellPoleGramPath d s) U V C i j t) :
    ActualConormalPairMatch (registeredCellPoleGramPath d s) V U C j i t := by
  filter_upwards [H] with q hq
  obtain ⟨A,B,E⟩ := hq
  have M := actual_cell_conormal_gram_symmetric (northLine d northPoleImpulse q) s j i
  have ex : barycentricConormalGram (registeredCellPoleGramPath d s q) j i =
      C q/(C q^2 - V q*U q) := by
    simpa only [registeredCellPoleGramPath, mul_comm (V q) (U q)] using M.trans E
  exact ⟨by simpa only [mul_comm (V q) (U q)] using B,
    by simpa only [mul_comm (V q) (U q)] using A,ex⟩

#print axioms actual_registered_pair_orders
#print axioms actual_pole_pair_match_swap
end
end SAQG.Causal.FacetTransport
