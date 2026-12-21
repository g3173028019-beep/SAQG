import Gravity.AffineCellBoundary

/-! The same Fubini/FTC identity on an actual spacelike affine tetrahedron
embedded in 4D. The induced proper volume is the pushforward of reference
Lebesgue measure with the Lorentz Gram square-root density. This does the
second, facet-to-its-triangles Stokes step in a common physical face chart. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators ContDiff
noncomputable section

structure SpacelikeAffineFacet where
  base : Coord
  tangent : Ref 3 →L[ℝ] Coord
  spacelike : ∀ u, u≠0 → 0<lorentz (tangent u) (tangent u)
  gramDetPos : 0 < Matrix.det (fun i j : Fin 3 =>
    lorentz (tangent (refAxis i)) (tangent (refAxis j)))

def SpacelikeAffineFacet.embed (F : SpacelikeAffineFacet) (y : Ref 3) : Coord :=
  F.base + F.tangent y

def SpacelikeAffineFacet.gram (F : SpacelikeAffineFacet) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => lorentz (F.tangent (refAxis i)) (F.tangent (refAxis j))

def SpacelikeAffineFacet.density (F : SpacelikeAffineFacet) : ℝ :=
  Real.sqrt F.gram.det

theorem SpacelikeAffineFacet.density_pos (F : SpacelikeAffineFacet) : 0<F.density :=
  Real.sqrt_pos.2 F.gramDetPos

def SpacelikeAffineFacet.properMeasure (F : SpacelikeAffineFacet) : Measure Coord :=
  ENNReal.ofReal F.density • Measure.map F.embed (volume.restrict (solid 3))

theorem SpacelikeAffineFacet.embed_C1 (F : SpacelikeAffineFacet) :
    ContDiff ℝ 1 F.embed :=
  contDiff_const.add F.tangent.contDiff

theorem SpacelikeAffineFacet.embed_derivative (F : SpacelikeAffineFacet) (y : Ref 3) :
    HasFDerivAt F.embed F.tangent y :=
  F.tangent.hasFDerivAt.const_add F.base

def SpacelikeAffineFacet.triangleFlux (F : SpacelikeAffineFacet) (k : Fin 3)
    (φ : Coord → ℝ) : ℝ :=
  ∫ y in solid 2, φ (F.embed (k.insertNth (height y) y))-φ (F.embed (k.insertNth 0 y))

theorem SpacelikeAffineFacet.coordinate_stokes (F : SpacelikeAffineFacet)
    (φ : Coord → ℝ) (hφ : ContDiff ℝ 1 φ) (k : Fin 3) :
    (∫ x, derivativeIn (F.tangent (refAxis k)) φ x ∂F.properMeasure) =
      F.density*F.triangleFlux k φ := by
  have hc : ContDiff ℝ 1 (φ ∘ F.embed) := hφ.comp F.embed_C1
  have hD : Continuous (derivativeIn (F.tangent (refAxis k)) φ) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have he y : derivativeIn (F.tangent (refAxis k)) φ (F.embed y) =
      axisD k (φ ∘ F.embed) y := by
    have h := ((hφ.differentiable (by norm_num) (F.embed y)).hasFDerivAt.comp
      y (F.embed_derivative y)).fderiv
    unfold derivativeIn axisD
    rw [h]
    rfl
  unfold SpacelikeAffineFacet.properMeasure
  rw [integral_smul_measure,ENNReal.toReal_ofReal F.density_pos.le,
    integral_map F.embed_C1.continuous.measurable.aemeasurable hD.aestronglyMeasurable]
  simp_rw [smul_eq_mul,he]
  rw [reference_simplex_flux k (φ ∘ F.embed) hc]
  rfl

theorem SpacelikeAffineFacet.tangential_stokes (F : SpacelikeAffineFacet)
    (φ : Coord → ℝ) (hφ : ContDiff ℝ 1 φ) (v : Ref 3) :
    (∫ x, derivativeIn (F.tangent v) φ x ∂F.properMeasure) =
      ∑ k : Fin 3, v k*F.density*F.triangleFlux k φ := by
  have he (x : Coord) : derivativeIn (F.tangent v) φ x =
      ∑ k : Fin 3, v k*derivativeIn (F.tangent (refAxis k)) φ x := by
    unfold derivativeIn
    conv_lhs => rw [←refAxis_sum v]
    simp [map_sum,map_smul,smul_eq_mul]
  have hInt (k : Fin 3) : Integrable
      (fun x => v k*derivativeIn (F.tangent (refAxis k)) φ x) F.properMeasure := by
    have hψ : Continuous (fun x => v k*derivativeIn (F.tangent (refAxis k)) φ x) :=
      continuous_const.mul ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    unfold SpacelikeAffineFacet.properMeasure
    refine Integrable.smul_measure ?_ (by simp)
    rw [integrable_map_measure hψ.aestronglyMeasurable F.embed_C1.continuous.measurable.aemeasurable]
    exact ContinuousOn.integrableOn_compact (solid_compact 3)
      (hψ.comp F.embed_C1.continuous).continuousOn
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ => hInt k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul,F.coordinate_stokes φ hφ k]
  ring

end
end SAQG.Sections.Gravity.ReggeInterpolation
