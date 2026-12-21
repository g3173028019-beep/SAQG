import Gravity.AffineCellBoundary
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! First interior-facet regrouping: two actual affine cells based at
the same physical vertex with the same lower facet columns have exactly
the same face parameter measure. Their cofactor fluxes have opposite
orientation when their fourth determinants have opposite signs. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set MeasureTheory AffineStar SimplexStokes Matrix
open scoped BigOperators
noncomputable section

def AffineCell.columns (S : AffineCell) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix' S.physicalLinear.toLinearMap

theorem AffineCell.columns_apply (S : AffineCell) (i j : Fin 4) :
    S.columns i j=S.physicalLinear (refAxis j) i := by
  rw [AffineCell.columns,LinearMap.toMatrix'_apply]
  have he : Pi.single j (1:ℝ)=refAxis j := by
    funext k
    simp [refAxis,Pi.single_apply,eq_comm]
  rw [he]
  rfl

theorem AffineCell.columns_jacobian (S : AffineCell) :
    S.jacobian=|S.columns.det| := by
  simp [AffineCell.jacobian,AffineCell.columns,ContinuousLinearMap.det]

theorem AffineCell.columns_direction (S : AffineCell) (h : 0<S.h) (v : Coord) :
    S.columns *ᵥ S.directionCoeffs v=v := by
  funext i
  have he := congrFun (S.direction_expansion h v) i
  simpa [Matrix.mulVec,dotProduct,AffineCell.columns_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,mul_comm] using he

theorem affineReplacement_cofactor
    (A : Matrix (Fin 4) (Fin 4) ℝ) (x : Coord) (k : Fin 4) :
    (A.updateCol k (A *ᵥ x)).det=x k*A.det := by
  have he : A *ᵥ x=(fun i => ∑ j : Fin 4, x j • A i j) := by
    funext i
    simp [Matrix.mulVec,dotProduct,smul_eq_mul,mul_comm]
  rw [he,Matrix.det_updateCol_sum,smul_eq_mul]

theorem AffineCell.lower_flux_opposite (S T : AffineCell) (hs : 0<S.h) (ht : 0<T.h)
    (k : Fin 4) (v : Coord) (hSame : ∀ i j, j≠k → S.columns i j=T.columns i j)
    (hS : 0<S.columns.det) (hT : T.columns.det<0) :
    S.jacobian*S.directionCoeffs v k = -(T.jacobian*T.directionCoeffs v k) := by
  have hu : S.columns.updateCol k v = T.columns.updateCol k v := by
    ext i j
    simp only [Matrix.updateCol_apply]
    split_ifs with hj
    · rfl
    · exact hSame i j hj
  have h1 := affineReplacement_cofactor S.columns (S.directionCoeffs v) k
  have h2 := affineReplacement_cofactor T.columns (T.directionCoeffs v) k
  rw [T.columns_direction ht v] at h2
  rw [S.columns_direction hs v,hu,h2] at h1
  rw [S.columns_jacobian,T.columns_jacobian,abs_of_pos hS,abs_of_neg hT]
  linarith

def AffineCell.lowerParam (S : AffineCell) (k : Fin 4) (y : Ref 3) : Coord :=
  S.chartMap (k.insertNth 0 y)

theorem AffineCell.lowerParam_common (S T : AffineCell) (k : Fin 4)
    (hBase : S.base=T.base) (hSame : ∀ i j, j≠k → S.columns i j=T.columns i j)
    (y : Ref 3) : S.lowerParam k y=T.lowerParam k y := by
  let x : Coord := k.insertNth 0 y
  have he : S.physicalLinear x=T.physicalLinear x := by
    funext i
    have hExpand (P : AffineCell) : P.physicalLinear x i =
        ∑ j : Fin 4, x j * P.columns i j := by
      conv_lhs => rw [←refAxis_sum x]
      simp [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,AffineCell.columns_apply]
    rw [hExpand S,hExpand T]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j=k
    · subst j; simp [x]
    · rw [hSame i j hj]
  change S.base+S.physicalLinear x=T.base+T.physicalLinear x
  rw [hBase,he]

def AffineCell.lowerBoundaryTerm (S : AffineCell) (k : Fin 4) (v : Coord) (f : Coord → ℝ) : ℝ :=
  -(S.jacobian*S.directionCoeffs v k)*(∫ y in solid 3, f (S.lowerParam k y))

/-- Actual lower-face interior cancellation for a common test, or the
corresponding difference for two different cell traces. The face is
identified by physical ordered vertices, not by coordinate equality alone. -/
theorem shared_lower_boundary_regroup (S T : AffineCell) (hs : 0<S.h) (ht : 0<T.h)
    (k : Fin 4) (v : Coord) (f g : Coord → ℝ)
    (hBase : S.base=T.base) (hSame : ∀ i j, j≠k → S.columns i j=T.columns i j)
    (hS : 0<S.columns.det) (hT : T.columns.det<0) :
    S.lowerBoundaryTerm k v f+T.lowerBoundaryTerm k v g =
      -(S.jacobian*S.directionCoeffs v k) *
        ((∫ y in solid 3, f (S.lowerParam k y))-(∫ y in solid 3, g (S.lowerParam k y))) := by
  have hSign := S.lower_flux_opposite T hs ht k v hSame hS hT
  unfold AffineCell.lowerBoundaryTerm
  simp_rw [← S.lowerParam_common T k hBase hSame]
  rw [show T.jacobian*T.directionCoeffs v k= -(S.jacobian*S.directionCoeffs v k) by linarith]
  ring

end
end SAQG.Sections.Gravity.ReggeInterpolation
