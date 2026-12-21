import Gravity.MaterialActualMissingContractionAnnihilator
import Gravity.MaterialActualMovingMixedMatrix
import Gravity.MaterialCKActualTemporalDriveResponse

/-! Original §9 2745ff. The actual nine-normal C cofactor is projected
on the three moving normals orthogonal to all six spatial second
forms. This gives a genuine three-by-three time solve; neither C nor
the projected RHS is supplied by an unrelated matrix model. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open Matrix Filter
open scoped Matrix.Norms.Operator Matrix Topology BigOperators
noncomputable section
set_option maxHeartbeats 1650000

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def actualSourceMixedTimeCoefficients (C : Matrix (Fin 4) (Fin 4) ℝ) : Fin 3→ℝ :=
  fun i => C 0 i.succ

def actualSourceProjectedMixedRows (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3)
    (q : H) (d : Fin 4→H) (N : Fin 9→Tangent) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a i => targetPair κ (N (Fin.natAdd 6 a)) (secondForm F U Ui (d 0) (d i.succ) q)

def actualSourceProjectedTimeRhs (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3)
    (q : H) (d : Fin 4→H) (N : Fin 9→Tangent) : Fin 3→ℝ :=
  fun a => -(targetPair κ (N (Fin.natAdd 6 a)) (secondForm F U Ui (d 0) (d 0) q))/2

private theorem actual_symmetric_time_contraction (C D : Matrix (Fin 4) (Fin 4) ℝ)
    (hC : ∀ i j,C i j=C j i) (hD : ∀ i j,D i j=D j i)
    (ht : C 0 0=1) (hs : ∀ i j : Fin 3, D i.succ j.succ=0) :
    (∑ i, ∑ j, C i j * D i j) = D 0 0 + 2 * ∑ i : Fin 3, C 0 i.succ * D 0 i.succ := by
  have E (i : Fin 3) : (∑ j : Fin 4,C i.succ j * D i.succ j) = C 0 i.succ * D 0 i.succ := by
    rw [Fin.sum_univ_succ,hC i.succ 0,hD i.succ 0]
    simp [hs]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f:=fun j => C 0 j * D 0 j), ht, one_mul]
  simp_rw [E]
  ring

theorem original_computed_C_exact_physical_projected_time_rows
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (hf : AnalyticFieldAt F U Ui q) (d : Fin 4→H) (N : Fin 9→Tangent)
    (hr : (actualMaterialNineNormalMatrix κ F U Ui q d N).det ≠ 0)
    (hs : ∀ a i j : Fin 3, targetPair κ (N (Fin.natAdd 6 a))
      (secondForm F U Ui (d i.succ) (d j.succ) q)=0) :
    actualSourceProjectedMixedRows κ F U Ui q d N *ᵥ
      actualSourceMixedTimeCoefficients (actualMaterialMissingArray κ F U Ui q d N) =
        actualSourceProjectedTimeRhs κ F U Ui q d N := by
  funext a
  let C := actualMaterialMissingArray κ F U Ui q d N
  let D : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j => targetPair κ (N (Fin.natAdd 6 a)) (secondForm F U Ui (d i) (d j) q)
  let w : Fin 9 → ℝ := Pi.single (Fin.natAdd 6 a) 1
  have Z0 := original_actual_material_computed_C_annihilates_normal_span κ hf d N w hr
  have sel : (∑ ℓ : Fin 9, w ℓ • N ℓ)=N (Fin.natAdd 6 a) := by
    classical
    rw [Finset.sum_eq_single (Fin.natAdd 6 a)]
    · simp [w]
    · intro b _ hb
      simp [w, Pi.single_eq_of_ne hb]
    · simp
  rw [sel] at Z0
  have ht := original_actual_material_missing_array_tt_and_symm κ F U Ui q d N
  have S : ∀ i j, D i j=D j i := by
    intro i j
    exact congrArg (targetPair κ (N (Fin.natAdd 6 a)))
      (raised_connection_torsion_free hf.lab hf.compact hf.inverse hf.inverseOn (d i) (d j))
  have Q : D 0 0 + 2 * (∑ i : Fin 3, C 0 i.succ * D 0 i.succ) = 0 :=
    (actual_symmetric_time_contraction C D ht.2 S ht.1 (hs a)).symm.trans Z0
  change (∑ i : Fin 3, D 0 i.succ * C 0 i.succ) = -(D 0 0)/2
  simp_rw [mul_comm (D 0 _) (C 0 _)]
  linarith only [Q]

theorem original_computed_C_physical_time_resolvent
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (hf : AnalyticFieldAt F U Ui q) (d : Fin 4→H) (N : Fin 9→Tangent)
    (hr : (actualMaterialNineNormalMatrix κ F U Ui q d N).det ≠ 0)
    (hs : ∀ a i j : Fin 3, targetPair κ (N (Fin.natAdd 6 a))
      (secondForm F U Ui (d i.succ) (d j.succ) q)=0)
    (hm : (actualSourceProjectedMixedRows κ F U Ui q d N).det ≠ 0) :
    actualSourceMixedTimeCoefficients (actualMaterialMissingArray κ F U Ui q d N) =
      (actualSourceProjectedMixedRows κ F U Ui q d N)⁻¹ *ᵥ
        actualSourceProjectedTimeRhs κ F U Ui q d N := by
  let M := actualSourceProjectedMixedRows κ F U Ui q d N
  have L := congrArg (fun v => M⁻¹ *ᵥ v)
    (original_computed_C_exact_physical_projected_time_rows κ hf d N hr hs)
  change M⁻¹ *ᵥ (M *ᵥ _) = _ at L
  rwa [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm),Matrix.one_mulVec] at L

#print axioms original_computed_C_exact_physical_projected_time_rows
#print axioms original_computed_C_physical_time_resolvent
end
end SAQG.Sections.Gravity.MaterialGramConnection
