import Gravity.Section11SolutionMeasure
import Mathlib.LinearAlgebra.Determinant

/-! Original §11.2, ll.3331–3338: signed Pfaffian and its actual
Lebesgue pushforward. The finite labels are dressed pairs (j,false),(j,true).
Construct the top form independently by alternatizing the product of
the bilinear pairings; do not define its value as the square root of det. -/
open scoped Matrix ENNReal
open Matrix MeasureTheory
namespace SAQG.Sections.Gravity.Section11
set_option autoImplicit false
noncomputable section
abbrev PairLabels (n : ℕ) := Fin n × Bool
abbrev PhaseCoordinates (n : ℕ) := PairLabels n → ℝ

def pairProductTerm {n : ℕ} (W : Matrix (PairLabels n) (PairLabels n) ℝ)
    (v : PairLabels n → PhaseCoordinates n) (j : Fin n) : ℝ :=
  v (j,false) ⬝ᵥ (W *ᵥ v (j,true))

private theorem pairProduct_off {n : ℕ} [DecidableEq (PairLabels n)] (W : Matrix (PairLabels n) (PairLabels n) ℝ)
    (v : PairLabels n → PhaseCoordinates n) (i : PairLabels n) (x : PhaseCoordinates n)
    (j : Fin n) (hj : j≠i.1) :
    pairProductTerm W (Function.update v i x) j = pairProductTerm W v j := by
  unfold pairProductTerm
  rw [Function.update_of_ne (fun e => hj (congrArg Prod.fst e)),
    Function.update_of_ne (fun e => hj (congrArg Prod.fst e))]

private theorem pairProduct_split {n : ℕ} [DecidableEq (PairLabels n)] (W : Matrix (PairLabels n) (PairLabels n) ℝ)
    (v : PairLabels n → PhaseCoordinates n) (i : PairLabels n) (x : PhaseCoordinates n) :
    (∏ j, pairProductTerm W (Function.update v i x) j) =
      pairProductTerm W (Function.update v i x) i.1 *
        ∏ j ∈ Finset.univ.erase i.1, pairProductTerm W v j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i.1)]
  congr 1
  exact Finset.prod_congr rfl fun j hj =>
    pairProduct_off W v i x j (Finset.ne_of_mem_erase hj)

def pairedBilinearMultilinear {n : ℕ} (W : Matrix (PairLabels n) (PairLabels n) ℝ) :
    (PairLabels n → PhaseCoordinates n) →ₘₗ[ℝ] ℝ where
  toFun v := ∏ j, pairProductTerm W v j
  map_update_add' := by
    intro _ v i x y
    change (∏ j, pairProductTerm W (Function.update v i (x+y)) j) =
      (∏ j, pairProductTerm W (Function.update v i x) j) +
      (∏ j, pairProductTerm W (Function.update v i y) j)
    simp only [pairProduct_split]
    obtain ⟨j,b⟩ := i
    cases b <;>
      simp [pairProductTerm,mulVec_add, dotProduct_add, add_dotProduct, add_mul]
  map_update_smul' := by
    intro _ v i c x
    change (∏ j, pairProductTerm W (Function.update v i (c•x)) j) =
      c • (∏ j, pairProductTerm W (Function.update v i x) j)
    simp only [pairProduct_split]
    obtain ⟨j,b⟩ := i
    cases b <;>
      simp [pairProductTerm,mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, mul_assoc]

def originalPfaffian {n : ℕ} (W : Matrix (PairLabels n) (PairLabels n) ℝ) : ℝ :=
  ((2:ℝ)^n * (Nat.factorial n : ℝ))⁻¹ *
    (pairedBilinearMultilinear W).alternatization (Pi.basisFun ℝ (PairLabels n))

theorem original_signed_pfaffian_congruence {n : ℕ}
    (B W : Matrix (PairLabels n) (PairLabels n) ℝ) :
    originalPfaffian (Bᵀ*W*B) = B.det * originalPfaffian W := by
  let e : Module.Basis (PairLabels n) ℝ (PhaseCoordinates n) :=
    Pi.basisFun ℝ (PairLabels n)
  have M : pairedBilinearMultilinear (Bᵀ*W*B) =
      (pairedBilinearMultilinear W).compLinearMap (fun _ => B.mulVecLin) := by
    ext v : 1
    rw [MultilinearMap.compLinearMap_apply]
    change (∏ j, pairProductTerm (Bᵀ*W*B) v j) =
      ∏ j, pairProductTerm W (fun i => B *ᵥ v i) j
    simp only [pairProductTerm,original_finite_symplectic_coordinate_pullback]
  let A := (pairedBilinearMultilinear W).alternatization
  have T : A (B.mulVecLin ∘ e) = B.det * A e := by
    calc
      _ = A e * e.det (B.mulVecLin ∘ e) := by
        have E := congrArg (fun f : PhaseCoordinates n [⋀^(PairLabels n)]→ₗ[ℝ] ℝ => f (B.mulVecLin ∘ e))
          (A.eq_smul_basis_det e)
        exact E
      _ = B.det * A e := by
        rw [e.det_comp, e.det_self, mul_one, Matrix.det_mulVecLin, mul_comm]
  change ((2:ℝ)^n * (Nat.factorial n : ℝ))⁻¹ *
      (pairedBilinearMultilinear (Bᵀ*W*B)).alternatization e =
    B.det * (((2:ℝ)^n * (Nat.factorial n : ℝ))⁻¹ * A e)
  rw [M, MultilinearMap.alternatization_compLinearMap]
  change _ * A (B.mulVecLin ∘ e) = _
  rw [T]
  ring

theorem original_absolute_literal_pfaffian_congruence {n : ℕ}
    (B W : Matrix (PairLabels n) (PairLabels n) ℝ) :
    |originalPfaffian (Bᵀ*W*B)| = |B.det| * |originalPfaffian W| := by
  rw [original_signed_pfaffian_congruence,abs_mul]

theorem original_literal_liouville_measure_pushforward {n : ℕ}
    (B W : Matrix (PairLabels n) (PairLabels n) ℝ) (B0 : B.det≠0) :
    Measure.map B.mulVecLin (ENNReal.ofReal |originalPfaffian (Bᵀ*W*B)| • volume) =
      ENNReal.ofReal |originalPfaffian W| • volume := by
  rw [original_absolute_literal_pfaffian_congruence, mul_comm,
    ENNReal.ofReal_mul (abs_nonneg _), ← smul_smul]
  have HM : Measurable B.mulVecLin := by fun_prop
  rw [Measure.map_smul _ HM.aemeasurable,original_history_weighted_lebesgue_pushforward B B0]

end
end SAQG.Sections.Gravity.Section11

#print axioms SAQG.Sections.Gravity.Section11.original_signed_pfaffian_congruence
#print axioms SAQG.Sections.Gravity.Section11.original_absolute_literal_pfaffian_congruence
#print axioms SAQG.Sections.Gravity.Section11.original_literal_liouville_measure_pushforward
