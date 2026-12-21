import Gravity.Section09ActualCorrectionRegisteredSlots

/-! Identity of the real thirteen-carrier rotation with the original
matrix path e^{y t₃}. In particular this uses the manuscript's actual
angular trivialization, not merely another end-point sign rule. -/
noncomputable section
open Matrix
open scoped Matrix Matrix.Norms.Operator ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace SAQG.Sections.Gravity.Smooth9.RingMask
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialNash SAQG.Sections.Gravity.QuietAnalyticChart

private def phasePlus (a : ℝ) : ℂ := (Real.cos (a/2):ℂ)+(Real.sin (a/2):ℂ)*Complex.I
private def phaseMinus (a : ℝ) : ℂ := (Real.cos (a/2):ℂ)-(Real.sin (a/2):ℂ)*Complex.I

private theorem phasePlus_negative (a : ℝ) : phasePlus (-a)=phaseMinus a := by
  have h : -a/2= -(a/2) := by ring
  simp [phasePlus,phaseMinus,h,Real.cos_neg,Real.sin_neg,sub_eq_add_neg]

private theorem phaseMinus_negative (a : ℝ) : phaseMinus (-a)=phasePlus a := by
  rw [←phasePlus_negative]
  simp

private theorem registered_path_diagonal (y : ℝ) :
    physicalAngularPath y=Matrix.diagonal ![phasePlus y,phaseMinus y,1] := by
  have E : y • physicalSeamT3 = Matrix.diagonal
      ![((y/2:ℝ):ℂ)*Complex.I,((-y/2:ℝ):ℂ)*Complex.I,0] := by
    unfold physicalSeamT3
    rw [←Matrix.diagonal_smul]
    congr 1
    funext i
    fin_cases i <;> simp [Algebra.smul_def] <;> ring
  unfold physicalAngularPath
  rw [E,Matrix.exp_diagonal]
  congr 1
  funext i
  fin_cases i
  · simp [phasePlus,←Complex.exp_eq_exp_ℂ,Complex.exp_mul_I]
  · simp [phaseMinus,←Complex.exp_eq_exp_ℂ,Complex.exp_mul_I,sub_eq_add_neg]
    rw [show -(y:ℂ)/2 = -((y:ℂ)/2) by ring,Complex.cos_neg,Complex.sin_neg,neg_mul]
  · simp

theorem original_registered_offsets_rotate_by_same_compact_matrix_path (y : ℝ) (v : FieldOffsets) :
    offOffset ((0:Spacetime),originalRotateRegisteredOffsets y v) =
      physicalAngularPath y * offOffset ((0:Spacetime),v) * physicalAngularPath (-y) := by
  rw [registered_path_diagonal,registered_path_diagonal,phasePlus_negative,phaseMinus_negative]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [offOffset,offBasis1,offBasis2,offBasis3,offBasis4,phasePlus,phaseMinus,
      originalRotateRegisteredOffsets] <;>
    apply Complex.ext <;>
    simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] <;>
    ring

#print axioms original_registered_offsets_rotate_by_same_compact_matrix_path
end SAQG.Sections.Gravity.Smooth9.RingMask
