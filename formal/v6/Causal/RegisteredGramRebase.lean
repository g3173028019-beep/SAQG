import Causal.AffineConormalRebase
import Causal.RegisteredExterior

/-! The affine change-of-basis is an isometry between the two registered
Gram reads of the same finite simplex length table. Thus the abstract
conormal re-marking applies to actual tent cell wedge frames. -/
namespace SAQG.Causal.FacetTransport
open Matrix
open scoped Matrix BigOperators
noncomputable section

def markedEdgeGram (sq : Fin 5→Fin 5→ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (sq 0 i.succ+sq 0 j.succ-sq i.succ j.succ)/2

def gramReading (G : Matrix (Fin 4) (Fin 4) ℝ) (x y : Fin 4→ℝ) : ℝ :=
  x ⬝ᵥ (G *ᵥ y)

theorem gram_reading_sub_right (G : Matrix (Fin 4) (Fin 4) ℝ) (x y z : Fin 4→ℝ) :
    gramReading G x (y-z)=gramReading G x y-gramReading G x z := by
  simp only [gramReading,mulVec_sub,dotProduct_sub]

theorem gram_reading_sub_left (G : Matrix (Fin 4) (Fin 4) ℝ) (x y z : Fin 4→ℝ) :
    gramReading G (x-y) z=gramReading G x z-gramReading G y z := by
  simp only [gramReading,sub_dotProduct]

theorem gram_reading_std_basis (G : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    gramReading G (Pi.single i 1) (Pi.single j 1)=G i j := by
  simp only [gramReading,mulVec_single_one,single_dotProduct,one_mul,col_apply]

theorem gram_reading_symmetric (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hG : Gᵀ=G) (x y : Fin 4→ℝ) :
    gramReading G x y=gramReading G y x := by
  unfold gramReading
  rw [dotProduct_comm x,← dotProduct_transpose_mulVec,hG]
  exact dotProduct_comm _ _

theorem marked_gram_is_symmetric (sq : Fin 5→Fin 5→ℝ) (sym : ∀ i j,sq i j=sq j i) :
    (markedEdgeGram sq)ᵀ=markedEdgeGram sq := by
  ext i j
  change (sq 0 j.succ+sq 0 i.succ-sq j.succ i.succ)/2 =
    (sq 0 i.succ+sq 0 j.succ-sq i.succ j.succ)/2
  rw [sym j.succ i.succ]
  ring

theorem marked_gram_recovers_all_distances (sq : Fin 5→Fin 5→ℝ)
    (sym : ∀ i j,sq i j=sq j i) (diag : ∀ i, sq i i=0) (i j : Fin 5) :
    gramReading (markedEdgeGram sq) (affineStdVertex i-affineStdVertex j)
      (affineStdVertex i-affineStdVertex j)=sq i j := by
  simp only [gram_reading_sub_left,gram_reading_sub_right]
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp [affineStdVertex,gramReading,diag]
    | succ j =>
      simp only [affineStdVertex,Fin.cases_zero,Fin.cases_succ,gram_reading_std_basis]
      simp only [gramReading,zero_dotProduct,mulVec_zero,dotProduct_zero,zero_sub,sub_neg_eq_add,
        zero_add,sub_zero]
      unfold markedEdgeGram
      rw [diag]
      ring
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      simp only [affineStdVertex,Fin.cases_zero,Fin.cases_succ,gram_reading_std_basis]
      simp only [gramReading,zero_dotProduct,mulVec_zero,dotProduct_zero,sub_zero]
      unfold markedEdgeGram
      rw [diag,sym i.succ 0]
      ring
    | succ j =>
      simp only [affineStdVertex,Fin.cases_succ,gram_reading_std_basis,markedEdgeGram,diag,sym j.succ i.succ]
      ring

theorem marked_gram_rebase (sq : Fin 5→Fin 5→ℝ)
    (sym : ∀ i j,sq i j=sq j i) (diag : ∀ i, sq i i=0) (π : Equiv.Perm (Fin 5)) :
    markedEdgeGram (fun i j => sq (π i) (π j)) =
      (affineRebase π)ᵀ*markedEdgeGram sq*affineRebase π := by
  let Q := markedEdgeGram sq
  let x := affineStdVertex
  have qsym : Qᵀ=Q := marked_gram_is_symmetric sq sym
  have d (i j : Fin 5) := marked_gram_recovers_all_distances sq sym diag i j
  ext i j
  have T : ((affineRebase π)ᵀ*Q*affineRebase π) i j =
      gramReading Q ((affineRebase π).col i) ((affineRebase π).col j) := by
    rw [Matrix.mul_assoc]
    simp only [gramReading,dotProduct,mulVec,Matrix.mul_apply,transpose_apply,col_apply]
  change (sq (π 0) (π i.succ)+sq (π 0) (π j.succ)-sq (π i.succ) (π j.succ))/2 =
    ((affineRebase π)ᵀ*Q*affineRebase π) i j
  rw [T,affine_rebase_column,affine_rebase_column,← d,← d,← d]
  simp only [gram_reading_sub_left,gram_reading_sub_right]
  rw [gram_reading_symmetric Q qsym (x (π i.succ)) (x (π j.succ)),
    gram_reading_symmetric Q qsym (x (π 0)) (x (π i.succ)),
    gram_reading_symmetric Q qsym (x (π 0)) (x (π j.succ))]
  ring

theorem actual_registered_rereading_conormal_pair (d : NorthLengthVariation)
    (frame : Fin 5→TentVertex) (π : Equiv.Perm (Fin 5)) (i j : Fin 5) :
    barycentricConormalGram
      (markedEdgeGram (fun a b => referenceVaried d (frame (π a)) (frame (π b)))) i j =
    barycentricConormalGram (markedEdgeGram (fun a b => referenceVaried d (frame a) (frame b))) (π i) (π j) := by
  rw [marked_gram_rebase (fun a b => referenceVaried d (frame a) (frame b))
    (fun _ _ => referenceLength_symm _ _ _) (fun _ => referenceLength_diag _ _) π]
  exact barycentric_conormal_pair_rebase _ _ _ _

#print axioms marked_gram_rebase
#print axioms actual_registered_rereading_conormal_pair
end
end SAQG.Causal.FacetTransport
