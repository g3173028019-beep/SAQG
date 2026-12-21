import Gravity.MaterialNashActualTorus
import Gravity.MaterialNashTorusTameProduct
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! The actual torus limit of summable Newton increments. Wick rotation,
formal coefficient replacement, and a completeness axiom are not used:
the result is an actual continuous periodic field with all spatial
derivatives, and convergence takes place in every true Fourier grade. -/
noncomputable section
open Finset Filter MeasureTheory UnitAddTorus
open scoped Topology BigOperators ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "T" => Torus ι
local notation "W" => Wave ι

theorem actual_torus_sup_le_grade_zero (f : C(T,ℂ)) (F : TorusRapid f) :
    ‖f‖≤torusGrade 0 f := by
  have hW : Summable (fun n : W=>‖coeffLin n f‖) := by
    have H := F 0
    change Summable (fun n : W=>torusGradeTerm 0 f n) at H
    simpa only [torusGradeTerm,pow_zero,one_mul] using H
  have Eq := (hasSum_mFourier_series_of_summable (f:=f) hW.of_norm).tsum_eq
  have H : Summable (fun n : W=>‖coeffLin n f • mFourier n‖) := by
    simpa only [norm_smul,mFourier_norm,mul_one] using hW
  calc
    ‖f‖ = ‖∑' n : W,coeffLin n f • mFourier n‖ := congrArg norm Eq.symm
    _ ≤ ∑' n : W,‖coeffLin n f • mFourier n‖ := norm_tsum_le_tsum_norm H
    _ = torusGrade 0 f := by simp only [torusGrade,torusGradeTerm,norm_smul,mFourier_norm,
      mul_one,pow_zero,one_mul]

theorem actual_torus_summable_in_all_grades (v : ℕ→C(T,ℂ)) (V : ∀ n,TorusRapid (v n))
    (Q : ∀ k,Summable (fun n=>torusGrade k (v n))) :
    Summable (fun n=>‖v n‖) ∧ TorusRapid (∑' n,v n) ∧
      ∀ k,torusGrade k (∑' n,v n)≤∑' n,torusGrade k (v n) := by
  have nS : Summable (fun n=>‖v n‖) :=
    (Q 0).of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>actual_torus_sup_le_grade_zero (v n) (V n))
  have Main (k : ℕ) : Summable (torusGradeTerm k (∑' n,v n)) ∧
      torusGrade k (∑' n,v n)≤∑' n,torusGrade k (v n) := by
    let B : ℕ×W→ℝ := fun p=>torusGradeTerm k (v p.1) p.2
    have N (p : ℕ×W) : 0≤B p := torusGradeTerm_nonneg _ _ _
    have BD : Summable B := (summable_prod_of_nonneg N).2 ⟨fun j=>V j k,Q k⟩
    have D := (summable_prod_of_nonneg (f:=fun p : W×ℕ=>B (p.2,p.1))
       (fun p=>N (p.2,p.1))).1 BD.prod_symm
    have H (n : W) : torusGradeTerm k (∑' j,v j) n≤∑' j,B (j,n) := by
      have S : Summable (fun j=>‖coeffLin n (v j)‖) := by
        have O : ‖coeffCLM n‖≤1 := by
          unfold coeffCLM
          apply LinearMap.mkContinuous_norm_le _ zero_le_one
        exact nS.of_nonneg_of_le (fun _=>norm_nonneg _) (fun j=>by
          change ‖(coeffCLM n) (v j)‖≤‖v j‖
          exact ((coeffCLM n).le_opNorm (v j)).trans
            (by simpa only [one_mul] using mul_le_mul_of_nonneg_right O (norm_nonneg (v j))))
      have Eq : coeffLin n (∑' j,v j)=∑' j,coeffLin n (v j) :=
        (coeffCLM n).map_tsum nS.of_norm
      unfold torusGradeTerm
      rw [Eq]
      apply (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm S)
        (pow_nonneg (waveWeight_pos n).le _)).trans_eq
      simp only [B,torusGradeTerm,tsum_mul_left]
    have S := D.2.of_nonneg_of_le (torusGradeTerm_nonneg _ _) H
    refine ⟨S,?_⟩
    calc
      _ ≤ ∑' n,∑' j,B (j,n) := S.tsum_le_tsum H D.2
      _ = ∑' j,∑' n,B (j,n) := (Summable.tsum_comm (f:=fun j n=>B (j,n)) BD)
      _ = _ := rfl
  exact ⟨nS,fun k=>(Main k).1,fun k=>(Main k).2⟩

/-- The limit and all tails are on the same continuous torus, and the
all-grade estimate is the literal tail of the summable correction norms. -/
theorem actual_torus_newton_series_completes (v : ℕ→C(T,ℂ)) (V : ∀ n,TorusRapid (v n))
    (Q : ∀ k,Summable (fun n=>torusGrade k (v n))) :
    let f := ∑' n,v n
    TorusRapid f ∧ ContDiff ℝ ∞ (torusLift f) ∧
    (∀ k n,torusGrade k (f-∑ j∈range n,v j)≤∑' j,torusGrade k (v (j+n))) ∧
    ∀ k,Tendsto (fun n=>torusGrade k (f-∑ j∈range n,v j)) atTop (𝓝 0) := by
  intro f
  have A := actual_torus_summable_in_all_grades v V Q
  have tailEq (n : ℕ) : f-∑ j∈range n,v j = ∑' j,v (j+n) := by
    change (∑' j,v j)-∑ j∈range n,v j=∑' j,v (j+n)
    rw [←A.1.of_norm.sum_add_tsum_nat_add n]
    abel
  have B (k n : ℕ) : torusGrade k (f-∑ j∈range n,v j)≤∑' j,torusGrade k (v (j+n)) := by
    rw [tailEq]
    exact (actual_torus_summable_in_all_grades (fun j=>v (j+n)) (fun j=>V (j+n))
      (fun k=>(summable_nat_add_iff n).2 (Q k))).2.2 k
  refine ⟨A.2.1,(actual_torus_rapid_classically_smooth f A.2.1).1,B,?_⟩
  intro k
  have C : Tendsto (fun n=>∑' j,torusGrade k (v (j+n))) atTop (𝓝 0) := by
    have H := (tendsto_const_nhds (x:=∑' j,torusGrade k (v j))).sub (Q k).tendsto_sum_tsum_nat
    rw [sub_self] at H
    convert H using 1
    funext n
    rw [←(Q k).sum_add_tsum_nat_add n]
    abel
  exact squeeze_zero (fun n=>tsum_nonneg (torusGradeTerm_nonneg _ _)) (B k) C

#print axioms actual_torus_sup_le_grade_zero
#print axioms actual_torus_summable_in_all_grades
#print axioms actual_torus_newton_series_completes
end SAQG.Sections.Gravity.MaterialNash
