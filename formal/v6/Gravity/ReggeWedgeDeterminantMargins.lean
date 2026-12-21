import Gravity.ReggeUniformWedgeGram
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A geometric route to the scalar bounds used by the common strict
wedge tube, via determinants of actual Gram forms. The two 3D matrices
are facet Grams; the 4D one is the entire cell Gram in the chosen frame.
This file does not infer their uniform bounds from arbitrary meshes. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Metric
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1000000

def wedgeFacetMatrix (M : WedgeGram) (i : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j k => M (![0,1,i] j) (![0,1,i] k)

theorem wedgeFacet_det_eq (M : WedgeGram) (hM : ∀ i j,M i j=M j i) (i : Fin 4)
    (hd : wedgeTangentDet M≠0) :
    (wedgeFacetMatrix M i).det=wedgeTangentDet M*wedgeSchur M i i := by
  rw [Matrix.det_fin_three]
  change M 0 0*M 1 1*M i i-M 0 0*M 1 i*M i 1-M 0 1*M 1 0*M i i+
    M 0 1*M 1 i*M i 0+M 0 i*M 1 0*M i 1-M 0 i*M 1 1*M i 0=_
  rw [←hM 1 i,←hM 0 i,←hM 0 1]
  unfold wedgeTangentDet wedgeSchur wedgeScalarSchur at *
  let D := M 0 0*M 1 1-(M 0 1)^2
  change D≠0 at hd
  change _=D*(M i i-(M 1 1*M 0 i*M 0 i-M 0 1*(M 0 i*M 1 i+M 1 i*M 0 i)+
    M 0 0*M 1 i*M 1 i)/D)
  field_simp [hd]
  simp only [D]
  ring

private theorem wedgeMatrix_det_fin4_row (M : WedgeGram) :
    (Matrix.of M).det=
      M 0 0*(M 1 1*M 2 2*M 3 3-M 1 1*M 2 3*M 3 2-M 1 2*M 2 1*M 3 3+
        M 1 2*M 2 3*M 3 1+M 1 3*M 2 1*M 3 2-M 1 3*M 2 2*M 3 1)
      -M 0 1*(M 1 0*M 2 2*M 3 3-M 1 0*M 2 3*M 3 2-M 1 2*M 2 0*M 3 3+
        M 1 2*M 2 3*M 3 0+M 1 3*M 2 0*M 3 2-M 1 3*M 2 2*M 3 0)
      +M 0 2*(M 1 0*M 2 1*M 3 3-M 1 0*M 2 3*M 3 1-M 1 1*M 2 0*M 3 3+
        M 1 1*M 2 3*M 3 0+M 1 3*M 2 0*M 3 1-M 1 3*M 2 1*M 3 0)
      -M 0 3*(M 1 0*M 2 1*M 3 2-M 1 0*M 2 2*M 3 1-M 1 1*M 2 0*M 3 2+
        M 1 1*M 2 2*M 3 0+M 1 2*M 2 0*M 3 1-M 1 2*M 2 1*M 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Matrix.det_fin_three]
  change ((-1:ℝ)^0*M 0 0*
      (M 1 1*M 2 2*M 3 3-M 1 1*M 2 3*M 3 2-M 1 2*M 2 1*M 3 3+
        M 1 2*M 2 3*M 3 1+M 1 3*M 2 1*M 3 2-M 1 3*M 2 2*M 3 1)) +
    (((-1:ℝ)^1*M 0 1*
      (M 1 0*M 2 2*M 3 3-M 1 0*M 2 3*M 3 2-M 1 2*M 2 0*M 3 3+
        M 1 2*M 2 3*M 3 0+M 1 3*M 2 0*M 3 2-M 1 3*M 2 2*M 3 0)) +
    (((-1:ℝ)^2*M 0 2*
      (M 1 0*M 2 1*M 3 3-M 1 0*M 2 3*M 3 1-M 1 1*M 2 0*M 3 3+
        M 1 1*M 2 3*M 3 0+M 1 3*M 2 0*M 3 1-M 1 3*M 2 1*M 3 0)) +
     ((-1:ℝ)^3*M 0 3*
      (M 1 0*M 2 1*M 3 2-M 1 0*M 2 2*M 3 1-M 1 1*M 2 0*M 3 2+
        M 1 1*M 2 2*M 3 0+M 1 2*M 2 0*M 3 1-M 1 2*M 2 1*M 3 0))))=_
  ring

/-- The orientation-independent discriminant is exactly the negative
ratio of the full Lorentz Gram determinant to the spacelike hinge
determinant. This avoids asking for a separate angular separation. -/
theorem wedge_discriminant_full_det (M : WedgeGram) (hM : ∀ i j,M i j=M j i)
    (hd : wedgeTangentDet M≠0) :
    wedgeTangentDet M*wedgeGramDiscriminant (wedgeNormalPacket M).1
      (wedgeNormalPacket M).2.1 (wedgeNormalPacket M).2.2=-(Matrix.of M).det := by
  rw [wedgeMatrix_det_fin4_row]
  simp only [wedgeNormalPacket,wedgeGramDiscriminant,wedgeSchur,wedgeScalarSchur]
  rw [hM 1 0,hM 2 0,hM 3 0,hM 2 1,hM 3 1,hM 3 2]
  unfold wedgeTangentDet at *
  let D := M 0 0*M 1 1-(M 0 1)^2
  change D≠0 at hd
  change D*((M 2 3-(M 1 1*M 0 2*M 0 3-M 0 1*(M 0 2*M 1 3+M 1 2*M 0 3)+
    M 0 0*M 1 2*M 1 3)/D)^2-(M 2 2-(M 1 1*M 0 2*M 0 2-
    M 0 1*(M 0 2*M 1 2+M 1 2*M 0 2)+M 0 0*M 1 2*M 1 2)/D)*
    (M 3 3-(M 1 1*M 0 3*M 0 3-M 0 1*(M 0 3*M 1 3+M 1 3*M 0 3)+
    M 0 0*M 1 3*M 1 3)/D))=_
  field_simp [hd]
  simp only [D]
  ring

theorem compactWedgeClass_of_geometric_Gram_determinants
    (M : WedgeGram) (C μ U : ℝ) (hμ : 0<μ)
    (hM : ∀ i j,M i j=M j i) (hb : ‖M‖≤C)
    (hH : μ≤wedgeTangentDet M) (hHmax : wedgeTangentDet M≤U)
    (hf₂ : μ*U≤(wedgeFacetMatrix M 2).det) (hf₃ : μ*U≤(wedgeFacetMatrix M 3).det)
    (hLorentz : μ*U≤-(Matrix.of M).det) : M∈compactWedgeClass C μ := by
  have hD := hμ.trans_le hH
  refine ⟨by simpa only [mem_closedBall,dist_zero_right] using hb,?_⟩
  have hBound := mul_le_mul_of_nonneg_left hHmax hμ.le
  have hb' : wedgeTangentDet M*μ≤μ*U := by simpa only [mul_comm (wedgeTangentDet M) μ] using hBound
  refine ⟨by simpa only [abs_of_pos hD] using hH,?_,?_,?_⟩
  · apply (le_of_mul_le_mul_left ?_ hD)
    change wedgeTangentDet M*μ≤wedgeTangentDet M*wedgeSchur M 2 2
    rw [←wedgeFacet_det_eq M hM 2 hD.ne']
    exact hb'.trans hf₂
  · apply (le_of_mul_le_mul_left ?_ hD)
    change wedgeTangentDet M*μ≤wedgeTangentDet M*wedgeSchur M 3 3
    rw [←wedgeFacet_det_eq M hM 3 hD.ne']
    exact hb'.trans hf₃
  · apply (le_of_mul_le_mul_left ?_ hD)
    rw [wedge_discriminant_full_det M hM hD.ne']
    exact hb'.trans hLorentz

#print axioms wedgeFacet_det_eq
#print axioms wedge_discriminant_full_det
#print axioms compactWedgeClass_of_geometric_Gram_determinants
end
end SAQG.Sections.Gravity.ReggeInterpolation
