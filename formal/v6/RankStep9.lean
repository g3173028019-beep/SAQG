import Native9
open Matrix Filter Set
open scoped BigOperators Topology Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialGramProjection
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 2800
set_option autoImplicit false
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietMaterialReference hiding Tangent
open SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

open S09 (Launch)
attribute [local irreducible] movingLaboratory movingU movingInv
variable {p : ChartParameters}
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

abbrev M9 := Matrix (Fin 9) (Fin 9) ℝ
abbrev M3r := Matrix (Fin 3) (Fin 3) ℝ
def si : Fin 6 → Fin 9 := ![3,8,5,7,6,4]

private theorem row_split (A : M9) (v : Fin 9 → ℝ) (i : Fin 9) :
    (A *ᵥ v) i = (∑ j : Fin 6, A i (Fin.castAdd 3 j) * v (Fin.castAdd 3 j)) +
      ∑ j : Fin 3, A i (Fin.natAdd 6 j) * v (Fin.natAdd 6 j) := by
  exact Fin.sum_univ_add (a:=6) (b:=3) (fun j : Fin 9 => A i j * v j)

theorem rank_nine (A : M9) (B : M6) (D : M3r)
    (s : ∀ i j, A (si i) (Fin.castAdd 3 j) = B i j)
    (z : ∀ (i : Fin 6) (j : Fin 3), A (si i) (Fin.natAdd 6 j) = 0)
    (t : ∀ i j, A (Fin.castAdd 6 i) (Fin.natAdd 6 j) = D i j)
    (bs : B.det ≠ 0) (dt : D.det ≠ 0) : A.det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (A.isUnit_iff_isUnit_det).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  have q : A *ᵥ (x-y) = 0 := by rw [Matrix.mulVec_sub,h,sub_self]
  have u : B *ᵥ (fun j => (x-y) (Fin.castAdd 3 j)) = 0 := by
    funext i
    have E := congrFun q (si i)
    rw [row_split] at E
    simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply,s,z,zero_mul, Finset.sum_const_zero,add_zero] using E
  have hu := Matrix.eq_zero_of_mulVec_eq_zero bs u
  have hh (j : Fin 6) : (x-y) (Fin.castAdd 3 j) = 0 := congrFun hu j
  have v : D *ᵥ (fun j => (x-y) (Fin.natAdd 6 j)) = 0 := by
    funext i
    have E := congrFun q (Fin.castAdd 6 i)
    rw [row_split] at E
    simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply,hh,t,mul_zero,Finset.sum_const_zero,zero_add] using E
  have hv := Matrix.eq_zero_of_mulVec_eq_zero dt v
  apply sub_eq_zero.mp
  funext i
  exact Fin.addCases (m:=6) (n:=3) (motive:=fun j => (x-y) j=0) hh (fun j => congrFun hv j) i

omit [CompleteSpace H] in
theorem physical_rank (κ : ℝ) (F : H → Laboratory) (U Ui : H → M3) (q : H)
    (d : Fin 4 → H) (A : Fin 9 → Tangent)
    (s : (six (physical κ F U Ui q d A)).det ≠ 0)
    (z : ∀ a i j : Fin 3, targetPair κ (A (Fin.natAdd 6 a))
      (secondForm F U Ui (d i.succ) (d j.succ) q) = 0)
    (t : (actualSourceProjectedMixedRows κ F U Ui q d A).det ≠ 0) :
    (actualMaterialNineNormalMatrix κ F U Ui q d A).det ≠ 0 := by
  refine rank_nine _ _ ((-2:ℝ) • (actualSourceProjectedMixedRows κ F U Ui q d A)ᵀ) ?_ ?_ ?_ s ?_
  · intro i j
    fin_cases i <;> rfl
  · intro i j
    let z' (m n : Fin 3) := congrArg (fun w : ℝ => -2*w) (z j m n)
    have v (m n : Fin 3) : -2 * targetPair κ (A (Fin.natAdd 6 j))
        (secondForm F U Ui (d m.succ) (d n.succ) q) = 0 := (z' m n).trans (mul_zero _)
    fin_cases i
    · exact v 0 0
    · exact v 2 2
    · exact v 0 2
    · exact v 1 2
    · exact v 1 1
    · exact v 0 1
  · intro i j
    fin_cases i <;> rfl
  · rw [Matrix.det_smul,Matrix.det_transpose]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) t

#print axioms physical_rank
end
end SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
