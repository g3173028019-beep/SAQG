import Gravity.AffineSimplexStokes
import Mathlib.Analysis.Convex.Combination

/-! Actual Lebesgue simplex tests: identify the affine image with the convex
hull of the registered vertices, then resolve any physical derivative
direction into its four affine edge columns. This is the per-cell
distribution-to-oriented-face formula before regrouping shared facets. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation.SimplexStokes
open Set Filter MeasureTheory AffineStar
open scoped BigOperators ContDiff
noncomputable section

def simplexRefVertex {n : ℕ} : Option (Fin n) → Ref n
  | none => 0
  | some i => refAxis i

theorem refAxis_sum {n : ℕ} (x : Ref n) :
    (∑ i : Fin n, x i • refAxis i)=x := by
  funext j
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,refAxis,mul_ite,Finset.sum_ite_eq']

theorem solid_convex (n : ℕ) : Convex ℝ (solid n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_,?_⟩
  · change 0≤a*x i+b*y i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · change (∑ i : Fin n, (a*x i+b*y i))≤1
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    have hax := mul_le_mul_of_nonneg_left hx.2 ha
    have hby := mul_le_mul_of_nonneg_left hy.2 hb
    linarith

theorem solid_eq_vertexHull (n : ℕ) :
    solid n=convexHull ℝ (range (simplexRefVertex (n:=n))) := by
  apply Subset.antisymm _ (convexHull_min _ (solid_convex n))
  · intro x hx
    let w : Option (Fin n) → ℝ := fun i => i.elim (height x) x
    have hw₀ : ∀ i : Option (Fin n), 0≤w i := by
      rintro (_|i)
      · exact height_nonneg hx
      · exact hx.1 i
    have hw₁ : (∑ i : Option (Fin n), w i)=1 := by
      rw [Fintype.sum_option]
      change height x+(∑ i : Fin n,x i)=1
      unfold height
      ring
    have hsum : (∑ i : Option (Fin n), w i • simplexRefVertex i)=x := by
      rw [Fintype.sum_option]
      change height x • (0:Ref n)+(∑ i : Fin n,x i • refAxis i)=x
      rw [smul_zero,zero_add,refAxis_sum]
    rw [←hsum]
    exact (convex_convexHull _ _).sum_mem (fun i _ => hw₀ i) hw₁
      (fun i _ => subset_convexHull _ _ ⟨i,rfl⟩)
  · rintro _ ⟨(_|i),rfl⟩
    · simp [simplexRefVertex,solid]
    · refine ⟨fun j => ?_,?_⟩
      · change 0≤(if i=j then (1:ℝ) else 0)
        split_ifs <;> norm_num
      · simp [simplexRefVertex,refAxis,Finset.sum_ite_eq]

end
end SAQG.Sections.Gravity.ReggeInterpolation.SimplexStokes

namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set MeasureTheory AffineStar SimplexStokes
open scoped BigOperators ContDiff
noncomputable section

def AffineCell.affineRefMap (S : AffineCell) : Coord →ᵃ[ℝ] Coord where
  toFun := S.chartMap
  linear := S.physicalLinear.toLinearMap
  map_vadd' p v := by
    change S.chartMap (v+p)=S.physicalLinear v+S.chartMap p
    unfold AffineCell.chartMap
    rw [map_add]
    abel

theorem AffineCell.physicalSimplex_eq_registeredHull (S : AffineCell) :
    S.physicalSimplex=convexHull ℝ (range S.vertex) := by
  unfold AffineCell.physicalSimplex
  rw [solid_eq_vertexHull]
  change S.affineRefMap '' convexHull ℝ (range simplexRefVertex)=_
  rw [S.affineRefMap.image_convexHull,←range_comp]
  congr 2
  funext i
  rcases i with _|i
  · simp [AffineCell.affineRefMap,AffineCell.chartMap,AffineCell.physicalLinear,
      AffineCell.vertex,refVertex,simplexRefVertex]
  · rfl

theorem AffineCell.physicalSimplex_compact (S : AffineCell) : IsCompact S.physicalSimplex :=
  (solid_compact 4).image S.chartMap_C1.continuous

def AffineCell.directionCoeffs (S : AffineCell) (v : Coord) (k : Fin 4) : ℝ :=
  S.frame.symm v k / S.h

theorem AffineCell.direction_expansion (S : AffineCell) (h : 0<S.h) (v : Coord) :
    (∑ k : Fin 4, S.directionCoeffs v k • S.physicalLinear (refAxis k))=v := by
  have he (k : Fin 4) : S.directionCoeffs v k • S.physicalLinear (refAxis k) =
      S.frame (S.frame.symm v k • refAxis k) := by
    unfold AffineCell.directionCoeffs AffineCell.physicalLinear
    change (S.frame.symm v k / S.h) • (S.h • S.frame (refAxis k)) = _
    rw [smul_smul,div_mul_cancel₀ _ h.ne',map_smul]
  simp_rw [he,←map_sum,refAxis_sum,ContinuousLinearEquiv.apply_symm_apply]

theorem AffineCell.directional_boundary (S : AffineCell) (h : 0<S.h) (v : Coord)
    (f : Coord → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ x in S.physicalSimplex, derivativeIn v f x)=
      ∑ k : Fin 4, S.directionCoeffs v k * S.jacobian *
        (∫ y in solid 3, (f (S.chartMap (k.insertNth (height y) y))-
          f (S.chartMap (k.insertNth 0 y)))) := by
  have he (x : Coord) : derivativeIn v f x=∑ k : Fin 4,
      S.directionCoeffs v k*derivativeIn (S.physicalLinear (refAxis k)) f x := by
    unfold derivativeIn
    conv_lhs => rw [←S.direction_expansion h v]
    simp [map_sum,map_smul,smul_eq_mul]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => ?_)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul,S.physical_simplex_flux h i f hf]
    ring
  · have hd : Continuous (derivativeIn (S.physicalLinear (refAxis i)) f) :=
      (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact ContinuousOn.integrableOn_compact S.physicalSimplex_compact (continuous_const.mul hd).continuousOn

def AffineCell.faceTestFlux (S : AffineCell) (v : Coord) (f : Coord → ℝ) : ℝ :=
  ∑ k : Fin 4, S.directionCoeffs v k*S.jacobian*
    (∫ y in solid 3, (f (S.chartMap (k.insertNth (height y) y))-
      f (S.chartMap (k.insertNth 0 y))))

/-- Explicit per-simplex weak linearized scalar reduction. The actual
piecewise Regge tensor is constant on the simplex; one derivative goes
to oriented physical face flux against the differentiated test. Shared
facet cancellation and the subsequent hinge-boundary step are separate. -/
theorem regge_cell_distribution_faces (η : Fin 4 → Fin 4 → ℝ) (S : AffineCell)
    (h : 0<S.h) (g : Coord → EdgeMetric Coord) (φ : Coord → ℝ) (hc : ContDiff ℝ 2 φ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
      weight η a b i j * interpolant S g (axis i) (axis j) *
        (∫ x in S.physicalSimplex, derivativeIn (axis b) (derivativeIn (axis a) φ) x)) =
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
      weight η a b i j * interpolant S g (axis i) (axis j) *
        S.faceTestFlux (axis b) (derivativeIn (axis a) φ) := by
  have he (a b : Fin 4) :
      (∫ x in S.physicalSimplex, derivativeIn (axis b) (derivativeIn (axis a) φ) x) =
      S.faceTestFlux (axis b) (derivativeIn (axis a) φ) :=
    S.directional_boundary h (axis b) (derivativeIn (axis a) φ) (directional_contDiff_one hc (axis a))
  simp only [he]

end
end SAQG.Sections.Gravity.ReggeInterpolation
