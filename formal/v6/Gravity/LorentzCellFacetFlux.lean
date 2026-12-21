import Gravity.GeometricFacetNormal
import Gravity.AffineFacetCofactor

/-! The invariant flat 4-volume factor and a genuine outward proper
flux on every spacelike lower face of a Lorentz affine cell. The timelike
unit normal introduces a minus sign in Lorentzian divergence. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes Matrix
open scoped BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 1100000

def backgroundGram : Matrix (Fin 4) (Fin 4) ℝ := flatPair.toMatrix'

theorem backgroundGram_apply (i j : Fin 4) : backgroundGram i j=lorentz (axis i) (axis j) := by
  unfold backgroundGram
  rw [LinearMap.BilinForm.toMatrix'_apply]
  have h (k : Fin 4) : Pi.single k (1:ℝ)=axis k := by
    funext l
    simp [Pi.single_apply,axis,eq_comm]
  rw [h,h]
  rfl

theorem backgroundGram_det : backgroundGram.det= -(1/1000:ℝ) := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,
    Fin.succAbove,backgroundGram_apply,lorentz,d4,axis,tilt]

def invariantVolumeFactor : ℝ := Real.sqrt (-backgroundGram.det)

theorem invariantVolumeFactor_pos : 0 < invariantVolumeFactor := by
  unfold invariantVolumeFactor
  rw [backgroundGram_det]
  apply Real.sqrt_pos.mpr
  norm_num

def AffineCell.fullGram (S : AffineCell) : Matrix (Fin 4) (Fin 4) ℝ :=
  (flatPair.comp S.physicalLinear.toLinearMap S.physicalLinear.toLinearMap).toMatrix'

theorem AffineCell.fullGram_apply (S : AffineCell) (i j : Fin 4) :
    S.fullGram i j=flatPair (S.physicalLinear (refAxis i)) (S.physicalLinear (refAxis j)) := by
  rw [AffineCell.fullGram,LinearMap.BilinForm.toMatrix'_apply]
  have h (k : Fin 4) : Pi.single k (1:ℝ)=refAxis k := by
    funext l
    simp [Pi.single_apply,refAxis,eq_comm]
  rw [h,h]
  rfl

theorem AffineCell.fullGram_det (S : AffineCell) :
    S.fullGram.det=backgroundGram.det*S.columns.det^2 := by
  unfold AffineCell.fullGram
  rw [LinearMap.BilinForm.toMatrix'_comp]
  change (S.columns.transpose*backgroundGram*S.columns).det=_
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  ring

theorem AffineCell.fullGram_density (S : AffineCell) :
    Real.sqrt (-S.fullGram.det)=invariantVolumeFactor*S.jacobian := by
  rw [S.fullGram_det,←neg_mul,Real.sqrt_mul,Real.sqrt_sq_eq_abs,S.columns_jacobian]
  · rfl
  · rw [backgroundGram_det]
    norm_num

theorem AffineCell.jacobian_pos (S : AffineCell) (h : 0<S.h) : 0<S.jacobian := by
  unfold AffineCell.jacobian
  have hi : Function.Injective S.physicalLinear := by
    intro x y he
    exact S.chartMap_injective h (by unfold AffineCell.chartMap; rw [he])
  have hd : S.physicalLinear.det≠0 := by
    intro h0
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h0) (LinearMap.ker_eq_bot.mpr hi)
  exact abs_pos.mpr hd

theorem AffineCell.fullGram_det_neg (S : AffineCell) (h : 0<S.h) :
    S.fullGram.det<0 := by
  have hp : 0<Real.sqrt (-S.fullGram.det) := by
    rw [S.fullGram_density]
    exact mul_pos invariantVolumeFactor_pos (S.jacobian_pos h)
  exact neg_pos.mp (Real.sqrt_pos.mp hp)

theorem AffineCell.fullGram_pair (S : AffineCell) (u v : Coord) :
    flatPair (S.physicalLinear u) (S.physicalLinear v)=∑ i, u i*(S.fullGram *ᵥ v) i := by
  have he (x : Coord) : S.physicalLinear x=∑ i : Fin 4, x i • S.physicalLinear (refAxis i) := by
    conv_lhs => rw [←refAxis_sum x]
    simp [map_sum,map_smul]
  have hL : flatPair (S.physicalLinear u) (S.physicalLinear v)=
      ∑ i : Fin 4,u i*flatPair (S.physicalLinear (refAxis i)) (S.physicalLinear v) := by
    rw [he u,map_sum]
    simp only [map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  have hR (i : Fin 4) : flatPair (S.physicalLinear (refAxis i)) (S.physicalLinear v)=
      (S.fullGram *ᵥ v) i := by
    rw [he v]
    simp only [map_sum,map_smul,smul_eq_mul,Matrix.mulVec,dotProduct,AffineCell.fullGram_apply]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hL,hR]

def AffineCell.lowerFaceGram (S : AffineCell) (k : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  S.fullGram.submatrix k.succAbove k.succAbove

def AffineCell.lowerFaceCofactor (S : AffineCell) (k : Fin 4) : Coord :=
  S.fullGram.cramer (refAxis k)

theorem AffineCell.lowerFaceCofactor_diag (S : AffineCell) (k : Fin 4) :
    S.lowerFaceCofactor k k=(S.lowerFaceGram k).det := by
  unfold AffineCell.lowerFaceCofactor AffineCell.lowerFaceGram
  rw [Matrix.cramer_eq_adjugate_mulVec]
  have he : (S.fullGram.adjugate *ᵥ refAxis k) k=S.fullGram.adjugate k k := by
    simp [Matrix.mulVec,dotProduct,refAxis,mul_ite]
  rw [he,Matrix.adjugate_fin_succ_eq_det_submatrix]
  fin_cases k <;> norm_num

theorem AffineCell.lowerFaceCofactor_pair (S : AffineCell) (k : Fin 4) (w : Coord) :
    flatPair (S.physicalLinear w) (S.physicalLinear (S.lowerFaceCofactor k))=S.fullGram.det*w k := by
  rw [S.fullGram_pair,AffineCell.lowerFaceCofactor,Matrix.mulVec_cramer]
  simp [refAxis,Pi.smul_apply,smul_eq_mul,mul_ite,mul_comm]

def AffineCell.outwardLorentzLower (S : AffineCell) (k : Fin 4) : Coord :=
  (-(Real.sqrt (-S.fullGram.det*(S.lowerFaceGram k).det))⁻¹) •
    S.physicalLinear (S.lowerFaceCofactor k)

theorem AffineCell.outwardLorentzLower_unit (S : AffineCell) (k : Fin 4)
    (h : 0<S.h) (hF : 0<(S.lowerFaceGram k).det) :
    flatPair (S.outwardLorentzLower k) (S.outwardLorentzLower k)= -1 := by
  have hp := mul_pos (neg_pos.mpr (S.fullGram_det_neg h)) hF
  have hs := Real.sq_sqrt hp.le
  have hn := (Real.sqrt_pos.mpr hp).ne'
  unfold AffineCell.outwardLorentzLower
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,S.lowerFaceCofactor_pair,
    S.lowerFaceCofactor_diag]
  field_simp
  rw [←neg_mul,hs]
  apply (div_eq_iff hp.ne').mpr
  ring

theorem AffineCell.outwardLorentzLower_contraction (S : AffineCell) (k : Fin 4)
    (h : 0<S.h) (hF : 0<(S.lowerFaceGram k).det) (u : Coord) :
    (-flatPair (S.physicalLinear u) (S.outwardLorentzLower k))*Real.sqrt (S.lowerFaceGram k).det =
      -(invariantVolumeFactor*S.jacobian*u k) := by
  have hn := neg_pos.mpr (S.fullGram_det_neg h)
  have hs := Real.sq_sqrt hn.le
  have hsn := (Real.sqrt_pos.mpr hn).ne'
  have hsf := (Real.sqrt_pos.mpr hF).ne'
  rw [←S.fullGram_density,AffineCell.outwardLorentzLower,map_smul,smul_eq_mul,
    S.lowerFaceCofactor_pair,Real.sqrt_mul hn.le]
  field_simp
  rw [hs]
  ring

end
end SAQG.Sections.Gravity.ReggeInterpolation
