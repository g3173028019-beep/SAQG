import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! §2.1 actual finite amplitude addition with record left in the
other degrees of freedom. The joint state and record trace are
literal; an endpoint measurement does not silently erase a record. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace
open InnerProductSpace
namespace SAQG.Quantum.Section02

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]

def actualJointAlternative (a b : E) (r s : EuclideanSpace ℂ ι) (i : ι) : E :=
  r i • a+s i • b

def actualUncollectedRecordProbability (P : E→ₗ[ℂ]E) (a b : E)
    (r s : EuclideanSpace ℂ ι) : ℝ :=
  ∑ i,‖P (actualJointAlternative a b r s i)‖^2

theorem original_record_resolved_interference (P : E→ₗ[ℂ]E) (a b : E)
    (r s : EuclideanSpace ℂ ι) :
    actualUncollectedRecordProbability P a b r s =
      ‖r‖^2*‖P a‖^2+‖s‖^2*‖P b‖^2+
        2*(⟪r,s⟫_ℂ*⟪P a,P b⟫_ℂ).re := by
  classical
  unfold actualUncollectedRecordProbability actualJointAlternative
  simp_rw [map_add,map_smul,norm_add_sq (𝕜:=ℂ),norm_smul,mul_pow,
    inner_smul_left,inner_smul_right]
  have hCross : (∑ i,2*RCLike.re (starRingEnd ℂ (r i)*(s i*⟪P a,P b⟫_ℂ)))=
      2*(⟪r,s⟫_ℂ*⟪P a,P b⟫_ℂ).re := by
    rw [←Finset.mul_sum]
    congr 1
    rw [PiLp.inner_apply,Finset.sum_mul]
    change (∑ i, Complex.reCLM (star (r i)*(s i*⟪P a,P b⟫_ℂ))) =
      Complex.reCLM (∑ i,⟪r i,s i⟫_ℂ*⟪P a,P b⟫_ℂ)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _=>?_ )
    have hj : ⟪r i,s i⟫_ℂ=star (r i)*s i := by
      rw [RCLike.inner_apply']
      rfl
    rw [hj,mul_assoc]
  have hR : (∑ i,‖r i‖^2*‖P a‖^2)=‖r‖^2*‖P a‖^2 := by
    rw [←Finset.sum_mul,←EuclideanSpace.norm_sq_eq]
  have hS : (∑ i,‖s i‖^2*‖P b‖^2)=‖s‖^2*‖P b‖^2 := by
    rw [←Finset.sum_mul,←EuclideanSpace.norm_sq_eq]
  simp only [Finset.sum_add_distrib] 
  rw [hCross,hR,hS]
  ring

theorem original_indistinguishable_record_coherent (P : E→ₗ[ℂ]E) (a b : E)
    (r : EuclideanSpace ℂ ι) (hr : ‖r‖=1) :
    actualUncollectedRecordProbability P a b r r=‖P (a+b)‖^2 := by
  unfold actualUncollectedRecordProbability actualJointAlternative
  simp_rw [←smul_add,map_smul,norm_smul,mul_pow]
  rw [←Finset.sum_mul,←EuclideanSpace.norm_sq_eq,hr,one_pow,one_mul]

theorem original_distinguishable_record_incoherent (P : E→ₗ[ℂ]E) (a b : E)
    (r s : EuclideanSpace ℂ ι) (hr : ‖r‖=1) (hs : ‖s‖=1) (hrs : ⟪r,s⟫_ℂ=0) :
    actualUncollectedRecordProbability P a b r s=‖P a‖^2+‖P b‖^2 := by
  rw [original_record_resolved_interference P a b r s,hr,hs,hrs]
  simp

theorem original_record_overlap_controls_coherent_cross_term (P : E→ₗ[ℂ]E) (a b : E)
    (r s : EuclideanSpace ℂ ι) (hr : ‖r‖=1) (hs : ‖s‖=1) :
    |actualUncollectedRecordProbability P a b r s-(‖P a‖^2+‖P b‖^2)| ≤
      2*‖⟪r,s⟫_ℂ‖*‖P a‖*‖P b‖ := by
  rw [original_record_resolved_interference P a b r s,hr,hs,one_pow,one_mul,one_mul,
    add_sub_cancel_left,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
  calc
    _ ≤ 2*‖⟪r,s⟫_ℂ*⟪P a,P b⟫_ℂ‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ ≤ 2*(‖⟪r,s⟫_ℂ‖*(‖P a‖*‖P b‖)) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)) (by norm_num)
    _ = _ := by ring

#print axioms original_record_resolved_interference
#print axioms original_indistinguishable_record_coherent
#print axioms original_distinguishable_record_incoherent
#print axioms original_record_overlap_controls_coherent_cross_term
end SAQG.Quantum.Section02
