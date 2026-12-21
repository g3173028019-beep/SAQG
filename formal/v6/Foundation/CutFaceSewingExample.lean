import Foundation.CutFaceBalance
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Nonvacuous pair of adjacent unit boxes. The induced SU(3)
field and tangent connection match, but each oriented compensator
face integral is nonzero. Unequal levels therefore really leave a
seam term; equal levels cancel nontrivially. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

def sewingExampleMatrix : Mat3 := !![Complex.I, 0, 0; 0, -Complex.I, 0; 0, 0, 1]
def sewingExampleT : Mat3 := !![0, 0, 1; 0, 0, 0; -1, 0, 0]
def sewingExampleS : Mat3 := !![0, 0, Complex.I; 0, 0, 0; Complex.I, 0, 0]

theorem sewingExampleMatrix_specialUnitary :
    sewingExampleMatrix ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sewingExampleMatrix,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
        Matrix.mul_apply, Fin.sum_univ_three,Matrix.one_apply,Complex.I_mul_I]
  · norm_num [sewingExampleMatrix,Matrix.det_fin_three,Complex.I_mul_I]

noncomputable def sewingExampleU : SmoothSU3 Space3 :=
  ⟨fun _ => sewingExampleMatrix,contDiff_const,fun _ => sewingExampleMatrix_specialUnitary⟩

theorem sewingExampleT_su3 : sewingExampleT ∈ su3SourceSpace := by
  change star sewingExampleT = -sewingExampleT ∧ sewingExampleT.trace = 0
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sewingExampleT,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  · norm_num [sewingExampleT,Matrix.trace_fin_three]

theorem sewingExampleS_su3 : sewingExampleS ∈ su3SourceSpace := by
  change star sewingExampleS = -sewingExampleS ∧ sewingExampleS.trace = 0
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sewingExampleS,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  · norm_num [sewingExampleS,Matrix.trace_fin_three]

noncomputable def sewingExampleConnection : SpecialUnitaryConnection Space3 := by
  let f : Space3 →ₗ[ℝ] Mat3 :=
    { toFun := fun a => a 1 • sewingExampleT + a 2 • sewingExampleS
      map_add' := fun a b => by simp [add_smul]; abel
      map_smul' := fun r a => by simp [mul_smul,smul_add] }
  have h (a : Space3) : f a ∈ su3SourceSpace := su3SourceSpace.add_mem
    (su3SourceSpace.smul_mem (a 1) sewingExampleT_su3)
    (su3SourceSpace.smul_mem (a 2) sewingExampleS_su3)
  exact ⟨fun _ => f,fun _ a => (h a).1,fun _ a => (h a).2⟩

def sewingExampleCut : OppositeBoxCut where
  axis := 0
  leftLower := fun _ => 0
  leftUpper := fun _ => 1
  rightLower := fun i => if i=0 then 1 else 0
  rightUpper := fun i => if i=0 then 2 else 1
  leftRegular := fun _ => by norm_num
  rightRegular := fun i => by by_cases h : i=0 <;> simp [h]
  lowerMatch := by
    funext j
    change (0:ℝ) = if (0:Fin 3).succAbove j = 0 then 1 else 0
    rw [if_neg (Fin.succAbove_ne _ _)]
  upperMatch := by
    funext j
    change (1:ℝ) = if (0:Fin 3).succAbove j = 0 then 2 else 1
    rw [if_neg (Fin.succAbove_ne _ _)]

theorem sewingExample_matched :
    MatchedInducedFaceData sewingExampleCut sewingExampleU sewingExampleU
      sewingExampleConnection.chart sewingExampleConnection.chart :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem sewingExample_adT (x : Space3) :
    vectorAd (inverseGauge sewingExampleU) x sewingExampleT = -sewingExampleS := by
  unfold vectorAd
  rw [inverseGauge_invField]
  change star sewingExampleMatrix * sewingExampleT * sewingExampleMatrix = -sewingExampleS
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sewingExampleMatrix,sewingExampleT,sewingExampleS,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply,Matrix.mul_apply,Fin.sum_univ_three,Complex.I_mul_I]

theorem sewingExample_adS (x : Space3) :
    vectorAd (inverseGauge sewingExampleU) x sewingExampleS = sewingExampleT := by
  unfold vectorAd
  rw [inverseGauge_invField]
  change star sewingExampleMatrix * sewingExampleS * sewingExampleMatrix = sewingExampleT
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sewingExampleMatrix,sewingExampleT,sewingExampleS,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply,Matrix.mul_apply,Fin.sum_univ_three,Complex.I_mul_I]

theorem sewingExample_face_density (x : Space3) :
    gaugeBoundaryCompensator sewingExampleU sewingExampleConnection.chart
      (spaceBasis 1) (spaceBasis 2) x = -4 := by
  have ht : sewingExampleConnection.chart x (spaceBasis 1) = sewingExampleT := by
    change (spaceBasis 1) 1 • sewingExampleT + (spaceBasis 1) 2 • sewingExampleS = _
    simp [spaceBasis,Pi.single_apply]
  have hs : sewingExampleConnection.chart x (spaceBasis 2) = sewingExampleS := by
    change (spaceBasis 2) 1 • sewingExampleT + (spaceBasis 2) 2 • sewingExampleS = _
    simp [spaceBasis,Pi.single_apply]
  have hd (a : Space3) : dM sewingExampleU.field x a = 0 := dM_constant _ _ _
  simp only [gaugeBoundaryCompensator,wedgeTrace,pwTracePair,Pi.add_apply,current,
    gaugeRightCurrent,hd,mul_zero,zero_mul,add_zero,Matrix.trace_zero,sub_self,zero_add,
    adDirections,ht,hs,sewingExample_adT,sewingExample_adS]
  norm_num [sewingExampleT,sewingExampleS,Matrix.trace_fin_three,Matrix.mul_apply,
    Fin.sum_univ_three,Complex.I_mul_I]

theorem sewingExample_upper_flux :
    upperFaceFlux (gaugeBoundaryCompensator sewingExampleU sewingExampleConnection.chart)
        sewingExampleCut.leftLower sewingExampleCut.leftUpper sewingExampleCut.axis = -4 := by
  let a : Face2 := fun _ => 0
  let b : Face2 := fun _ => 1
  change (∫ x in Icc a b, gaugeBoundaryCompensator sewingExampleU sewingExampleConnection.chart
    (spaceBasis 1) (spaceBasis 2) (Fin.insertNth 0 1 x)) = -4
  simp only [sewingExample_face_density,setIntegral_const]
  have h : a ≤ b := fun _ => zero_le_one
  rw [measureReal_def,Real.volume_Icc_pi_toReal h]
  simp [a,b]

theorem sewingExample_mismatched_seam (wL wR : ℂ) :
    wL * upperFaceFlux (gaugeBoundaryCompensator sewingExampleU sewingExampleConnection.chart)
      sewingExampleCut.leftLower sewingExampleCut.leftUpper sewingExampleCut.axis +
    wR * lowerFaceFlux (gaugeBoundaryCompensator sewingExampleU sewingExampleConnection.chart)
      sewingExampleCut.rightLower sewingExampleCut.rightUpper sewingExampleCut.axis =
        -4*(wL-wR) := by
  rw [matchedFace_compensator_weighted_residual sewingExampleCut sewingExampleU sewingExampleU
      sewingExampleConnection.chart sewingExampleConnection.chart sewingExample_matched,
    sewingExample_upper_flux,mul_comm]

end SAQG.Foundation.WessZumino
