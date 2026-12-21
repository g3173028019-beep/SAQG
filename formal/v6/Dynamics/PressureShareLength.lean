import Dynamics.PressureDirection
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Original proper length change in the actual logarithmic metric and
trace-normalized traceless strain basis used for the §25 pressure ray. -/
noncomputable section
namespace SAQG.Full.Dynamics.PressureShare
open Matrix NormedSpace PressureLineMoments
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

abbrev MaterialMat := Matrix (Fin 3) (Fin 3) ℝ
abbrev MaterialDir := Fin 3→ℝ

def materialStrainBasis (i : Fin 5) : MaterialMat :=
  ![(!![1,0,0;0,-1,0;0,0,0] : MaterialMat),
    !![(Real.sqrt 3)⁻¹,0,0;0,(Real.sqrt 3)⁻¹,0;0,0,-2*(Real.sqrt 3)⁻¹],
    !![0,1,0;1,0,0;0,0,0],!![0,0,1;0,0,0;1,0,0],!![0,0,0;0,0,1;0,1,0]] i

theorem material_strain_trace_normalized (i j : Fin 5) :
    (materialStrainBasis i).trace=0 ∧
      (materialStrainBasis i*materialStrainBasis j).trace=(if i=j then 2 else 0) := by
  have h3 : Real.sqrt (3:ℝ)^2=3 := Real.sq_sqrt (by norm_num)
  have hInv : (Real.sqrt (3:ℝ))⁻¹ ^ 2=1/3 := by rw [inv_pow,h3,inv_eq_one_div]
  have hDiag : (materialStrainBasis (1:Fin 5)*materialStrainBasis 1).trace=2 := by
    let u := (Real.sqrt (3:ℝ))⁻¹
    have hu : u^2=1/3 := hInv
    have hM : materialStrainBasis 1=!![u,0,0;0,u,0;0,0,-2*u] := rfl
    rw [hM]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.of_apply,
      Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Matrix.cons_val_fin_one,add_zero,zero_add,mul_zero,zero_mul]
    change u*u+(u*u+(-2*u)*(-2*u))=2
    nlinarith only [hu]
  constructor
  · fin_cases i <;> norm_num [materialStrainBasis,Matrix.trace,Fin.sum_univ_succ,
      Fin.sum_univ_zero] <;> ring
  · fin_cases i <;> fin_cases j <;>
      first | exact hDiag | norm_num [materialStrainBasis,Matrix.trace,Matrix.mul_apply,
        Fin.sum_univ_succ,Fin.mk.injEq,Fin.sum_univ_zero]

theorem material_strain_actual_direction_coeff (n : MaterialDir) (i : Fin 5) :
    (n ⬝ᵥ (materialStrainBasis i *ᵥ n))/2=strainRay (n 0) (n 1) (n 2) i := by
  have hr : Real.sqrt (3:ℝ)≠0 := by positivity
  fin_cases i <;>
    norm_num [materialStrainBasis,Matrix.mulVec,dotProduct,strainRay,Fin.sum_univ_succ,
      Fin.sum_univ_zero] <;> field_simp [hr] <;> ring

def materialStrainAlong (h : Fin 5→ℝ) : MaterialMat :=
  ∑ i,h i • materialStrainBasis i

theorem material_strain_basis_spans_symmetric_traceless (A : MaterialMat)
    (hS : Aᵀ=A) (hT : A.trace=0) : ∃ h : Fin 5→ℝ,materialStrainAlong h=A := by
  have hs (i j : Fin 3) : A j i=A i j := congrArg (fun X : MaterialMat => X i j) hS
  simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hT
  change A 0 0+(A 1 1+A 2 2)=0 at hT
  let r := Real.sqrt (3:ℝ)
  have hr : r≠0 := by unfold r; positivity
  have hd (t : ℝ) : (t*r/2)*r⁻¹=t/2 := by field_simp [hr]
  have hd' (t : ℝ) : (t*r/2)*(2*r⁻¹)=t := by field_simp [hr] <;> ring
  let h : Fin 5→ℝ := ![(A 0 0-A 1 1)/2,(A 0 0+A 1 1)*r/2,A 0 1,A 0 2,A 1 2]
  refine ⟨h,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [materialStrainAlong,materialStrainBasis,h,Fin.sum_univ_succ,Fin.sum_univ_zero,
      Matrix.add_apply,Matrix.zero_apply,Matrix.smul_apply,smul_eq_mul,← show r=Real.sqrt 3 from rfl,
      hd,hd'] <;> first | rfl | linarith [hs 0 1,hs 0 2,hs 1 2,hT]

def materialMetricDirectionRead (n : MaterialDir) : MaterialMat →L[ℝ] ℝ :=
  (show MaterialMat →ₗ[ℝ] ℝ from
   { toFun := fun G => n ⬝ᵥ (G *ᵥ n)
     map_add' := fun G H => by rw [Matrix.add_mulVec,dotProduct_add]
     map_smul' := fun c G => by rw [Matrix.smul_mulVec,dotProduct_smul] <;> rfl }).toContinuousLinearMap

def originalLogLengthChange (n : MaterialDir) (h : Fin 5→ℝ) (t : ℝ) :=
  Real.log (materialMetricDirectionRead n (NormedSpace.exp (t • materialStrainAlong h)))/2

theorem actual_held_log_length_derivative (n : MaterialDir) (h : Fin 5→ℝ)
    (hn : n 0^2+n 1^2+n 2^2=1) :
    HasDerivAt (originalLogLengthChange n h)
      (polarizationDot (strainRay (n 0) (n 1) (n 2)) h) 0 := by
  let T := materialStrainAlong h
  have H : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • T)) T 0 := by
    simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using
      hasDerivAt_exp_smul_const T (0:ℝ)
  have D := (materialMetricDirectionRead n).hasFDerivAt.comp_hasDerivAt (0:ℝ) H
  have h₀ : materialMetricDirectionRead n (NormedSpace.exp ((0:ℝ) • T))=1 := by
    simp only [zero_smul,NormedSpace.exp_zero]
    change n ⬝ᵥ ((1:MaterialMat) *ᵥ n)=1
    rw [Matrix.one_mulVec]
    simp only [dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (n 0*n 0)+(n 1*n 1+n 2*n 2)=1
    nlinarith [hn]
  have J := ((Real.hasDerivAt_log (show materialMetricDirectionRead n
      (NormedSpace.exp ((0:ℝ) • T))≠0 by rw [h₀]; norm_num)).comp (0:ℝ) D).div_const 2
  simp only [h₀,inv_one,one_mul] at J
  have E : materialMetricDirectionRead n T/2=polarizationDot (strainRay (n 0) (n 1) (n 2)) h := by
    unfold T materialStrainAlong
    rw [map_sum,Finset.sum_div]
    unfold polarizationDot
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,mul_div_assoc]
    change h i*((n ⬝ᵥ (materialStrainBasis i *ᵥ n))/2)=_
    rw [material_strain_actual_direction_coeff]
    ring
  rw [← E]
  exact J

#print axioms material_strain_trace_normalized
#print axioms material_strain_actual_direction_coeff
#print axioms material_strain_basis_spans_symmetric_traceless
#print axioms actual_held_log_length_derivative
end SAQG.Full.Dynamics.PressureShare
