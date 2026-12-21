import Gravity.EmbeddedFacetStokes
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Identify a projected lower triangle term with the actual induced
proper 2-area and unit outward conormal of the spacelike facet. The
cofactor gives both normalization and sign, with no flux calibration
equation assumed. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes SAQG.Gravity Matrix
open scoped BigOperators ContDiff
noncomputable section

private def lorentzRight (u : Coord) : Coord →ₗ[ℝ] ℝ where
  toFun v := lorentz u v
  map_add' v w := by
    unfold lorentz d4
    simp only [Pi.add_apply]
    ring
  map_smul' a v := by
    unfold lorentz d4
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

private def lorentzLinear : Coord →ₗ[ℝ] Coord →ₗ[ℝ] ℝ where
  toFun u := lorentzRight u
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change lorentz (u+v) w=lorentz u w+lorentz v w
    unfold lorentz d4
    simp only [Pi.add_apply]
    ring
  map_smul' a u := by
    apply LinearMap.ext
    intro w
    change lorentz (a • u) w=a*lorentz u w
    unfold lorentz d4
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

private theorem lorentz_smul_left (r : ℝ) (v w : Coord) :
    lorentz (r • v) w=r*lorentz v w := by
  change lorentzLinear (r • v) w=r*lorentzLinear v w
  rw [map_smul,LinearMap.smul_apply]
  rfl

private theorem lorentz_smul_right (r : ℝ) (v w : Coord) :
    lorentz v (r • w)=r*lorentz v w := by
  change lorentzRight v (r • w)=r*lorentzRight v w
  rw [map_smul]
  rfl

theorem SpacelikeAffineFacet.tangent_pair (F : SpacelikeAffineFacet) (u v : Ref 3) :
    lorentz (F.tangent u) (F.tangent v) = ∑ i : Fin 3, u i*(F.gram *ᵥ v) i := by
  have he (x : Ref 3) : F.tangent x=∑ i : Fin 3, x i • F.tangent (refAxis i) := by
    conv_lhs => rw [←refAxis_sum x]
    simp [map_sum,map_smul]
  have hL : lorentz (F.tangent u) (F.tangent v) =
      ∑ i : Fin 3, u i*lorentz (F.tangent (refAxis i)) (F.tangent v) := by
    change lorentzLinear (F.tangent u) (F.tangent v)=
      ∑ i : Fin 3, u i*lorentzLinear (F.tangent (refAxis i)) (F.tangent v)
    rw [he u,map_sum]
    simp [map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  have hR (i : Fin 3) : lorentz (F.tangent (refAxis i)) (F.tangent v) =
      (F.gram *ᵥ v) i := by
    change lorentzRight (F.tangent (refAxis i)) (F.tangent v)=_
    rw [he v]
    simp [map_sum,map_smul,smul_eq_mul,Matrix.mulVec,dotProduct,SpacelikeAffineFacet.gram,mul_comm,lorentzRight]
  simp_rw [hL,hR]

def SpacelikeAffineFacet.lowerGram (F : SpacelikeAffineFacet) (k : Fin 3) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  F.gram.submatrix k.succAbove k.succAbove

def SpacelikeAffineFacet.lowerDensity (F : SpacelikeAffineFacet) (k : Fin 3) : ℝ :=
  Real.sqrt (F.lowerGram k).det

def SpacelikeAffineFacet.cofactor (F : SpacelikeAffineFacet) (k : Fin 3) : Ref 3 :=
  F.gram.cramer (refAxis k)

theorem SpacelikeAffineFacet.gram_cofactor (F : SpacelikeAffineFacet) (k : Fin 3) :
    F.gram *ᵥ F.cofactor k = F.gram.det • refAxis k :=
  Matrix.mulVec_cramer _ _

theorem SpacelikeAffineFacet.cofactor_diag (F : SpacelikeAffineFacet) (k : Fin 3) :
    F.cofactor k k=(F.lowerGram k).det := by
  unfold SpacelikeAffineFacet.cofactor SpacelikeAffineFacet.lowerGram
  rw [Matrix.cramer_eq_adjugate_mulVec]
  have he : (F.gram.adjugate *ᵥ refAxis k) k=F.gram.adjugate k k := by
    simp [Matrix.mulVec,dotProduct,refAxis,mul_ite]
  rw [he,Matrix.adjugate_fin_succ_eq_det_submatrix]
  fin_cases k <;> norm_num

theorem SpacelikeAffineFacet.cofactor_pair (F : SpacelikeAffineFacet) (k : Fin 3) (u : Ref 3) :
    lorentz (F.tangent u) (F.tangent (F.cofactor k))=F.gram.det*u k := by
  rw [F.tangent_pair,F.gram_cofactor]
  simp [refAxis,Pi.smul_apply,smul_eq_mul,mul_ite,mul_comm]

theorem SpacelikeAffineFacet.lowerGram_pos (F : SpacelikeAffineFacet) (k : Fin 3) :
    0<(F.lowerGram k).det := by
  have hd : 0<F.gram.det := F.gramDetPos
  have hn : F.cofactor k≠0 := by
    intro hz
    have e := congrFun (F.gram_cofactor k) k
    rw [hz,Matrix.mulVec_zero] at e
    simp [refAxis,Pi.smul_apply,smul_eq_mul] at e
    linarith
  have hPos := F.spacelike _ hn
  rw [F.cofactor_pair k (F.cofactor k),F.cofactor_diag k] at hPos
  exact pos_of_mul_pos_right hPos hd.le

def SpacelikeAffineFacet.outwardLower (F : SpacelikeAffineFacet) (k : Fin 3) : Coord :=
  (-(Real.sqrt (F.gram.det*(F.lowerGram k).det))⁻¹) • F.tangent (F.cofactor k)

theorem SpacelikeAffineFacet.lower_conormal_flux (F : SpacelikeAffineFacet) (k : Fin 3) (u : Ref 3) :
    lorentz (F.tangent u) (F.outwardLower k)*F.lowerDensity k = -(F.density*u k) := by
  have hd : 0<F.gram.det := F.gramDetPos
  have hA := F.lowerGram_pos k
  have hsd : Real.sqrt F.gram.det≠0 := (Real.sqrt_pos.2 hd).ne'
  have hsA : Real.sqrt (F.lowerGram k).det≠0 := (Real.sqrt_pos.2 hA).ne'
  have he := Real.sq_sqrt hd.le
  unfold SpacelikeAffineFacet.outwardLower SpacelikeAffineFacet.lowerDensity SpacelikeAffineFacet.density
  rw [lorentz_smul_right,F.cofactor_pair,Real.sqrt_mul hd.le]
  calc
    _ = -(F.gram.det*u k/Real.sqrt F.gram.det) := by field_simp
    _ = _ := by
      apply congrArg Neg.neg
      apply (div_eq_iff hsd).2
      calc
        _ = (Real.sqrt F.gram.det)^2*u k := congrArg (fun z => z*u k) he.symm
        _ = _ := by ring

theorem SpacelikeAffineFacet.outwardLower_unit (F : SpacelikeAffineFacet) (k : Fin 3) :
    lorentz (F.outwardLower k) (F.outwardLower k)=1 := by
  have hd : 0<F.gram.det*(F.lowerGram k).det := mul_pos F.gramDetPos (F.lowerGram_pos k)
  have hs : Real.sqrt (F.gram.det*(F.lowerGram k).det)≠0 := (Real.sqrt_pos.2 hd).ne'
  have he := Real.sq_sqrt hd.le
  unfold SpacelikeAffineFacet.outwardLower
  rw [lorentz_smul_left,lorentz_smul_right,F.cofactor_pair,F.cofactor_diag]
  calc
    _ = F.gram.det*(F.lowerGram k).det/(Real.sqrt (F.gram.det*(F.lowerGram k).det))^2 := by
      field_simp
    _ = 1 := by rw [he,div_self hd.ne']

theorem SpacelikeAffineFacet.outwardLower_orthogonal (F : SpacelikeAffineFacet) (k : Fin 3)
    (u : Ref 3) (hu : u k=0) :
    lorentz (F.tangent u) (F.outwardLower k)=0 := by
  rw [SpacelikeAffineFacet.outwardLower,lorentz_smul_right,F.cofactor_pair,hu,mul_zero,mul_zero]

theorem SpacelikeAffineFacet.outwardLower_points_out (F : SpacelikeAffineFacet) (k : Fin 3) :
    lorentz (F.tangent (refAxis k)) (F.outwardLower k)<0 := by
  have h := F.lower_conormal_flux k (refAxis k)
  have ha : 0<F.lowerDensity k := Real.sqrt_pos.2 (F.lowerGram_pos k)
  have hd := F.density_pos
  simp [refAxis] at h
  exact neg_of_mul_neg_left (by rw [h]; exact neg_lt_zero.2 hd) ha.le

def SpacelikeAffineFacet.lowerTriangleParam (F : SpacelikeAffineFacet) (k : Fin 3) (y : Ref 2) : Coord :=
  F.embed (k.insertNth 0 y)

def SpacelikeAffineFacet.lowerAreaMeasure (F : SpacelikeAffineFacet) (k : Fin 3) : Measure Coord :=
  ENNReal.ofReal (F.lowerDensity k) •
    Measure.map (F.lowerTriangleParam k) (volume.restrict (solid 2))

theorem SpacelikeAffineFacet.lowerArea_conormal_integral (F : SpacelikeAffineFacet)
    (k : Fin 3) (v : Ref 3) (φ : Coord → ℝ) (hφ : Continuous φ) :
    (∫ x, lorentz (F.tangent v) (F.outwardLower k)*φ x ∂F.lowerAreaMeasure k) =
      -(F.density*v k)*(∫ y in solid 2, φ (F.lowerTriangleParam k y)) := by
  have hParam : Continuous (F.lowerTriangleParam k) := F.embed_C1.continuous.comp
    (continuous_const.finInsertNth k continuous_id)
  have hd : 0≤F.lowerDensity k := Real.sqrt_nonneg _
  let c := lorentz (F.tangent v) (F.outwardLower k)
  have hIntegrand : Continuous (fun x => c*φ x) := continuous_const.mul hφ
  have hMap := integral_map (μ:=volume.restrict (solid 2))
    (f:=fun x => c*φ x) hParam.measurable.aemeasurable hIntegrand.aestronglyMeasurable
  unfold SpacelikeAffineFacet.lowerAreaMeasure
  change (∫ x, c*φ x ∂_) = _
  rw [integral_smul_measure,ENNReal.toReal_ofReal hd,hMap,integral_const_mul]
  calc
    _ = (c*F.lowerDensity k)*∫ y in solid 2, φ (F.lowerTriangleParam k y) := by
      simp only [smul_eq_mul]
      ring
    _ = _ := by rw [show c*F.lowerDensity k= -(F.density*v k) from F.lower_conormal_flux k v]

end
end SAQG.Sections.Gravity.ReggeInterpolation
