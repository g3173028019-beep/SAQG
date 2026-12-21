import Gravity.ReggeHingeQuadrature
import Gravity.NormalMetricVolumeBounds

/-! Actual physical 4-cell volume from its affine geometry and uniform
normalized inverse shape. Summing the cell scales uses ordinary
Lebesgue disjoint interiors and null frontiers, not quasi-uniformity or
a factor counting cells at a global maximum scale. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology Function
noncomputable section
set_option maxHeartbeats 1000000

def referenceCellVolume : ℝ := (volume : Measure (Ref 4)).real (solid 4)

theorem referenceCellVolume_pos : 0<referenceCellVolume := solid_positive_real_volume 4

theorem AffineCell.volume_real_eq_jacobian (S : AffineCell) (h : 0<S.h) :
    (volume : Measure Coord).real S.physicalSimplex=S.jacobian*referenceCellVolume := by
  have he := integral_image_eq_integral_abs_det_fderiv_smul (μ:=volume)
    (solid_closed 4).measurableSet (fun x _ => (S.chartMap_hasFDerivAt x).hasFDerivWithinAt)
    (S.chartMap_injective h).injOn (fun _ => (1:ℝ))
  have he' : (volume : Measure Coord).real S.physicalSimplex=referenceCellVolume*S.jacobian := by
    simpa only [AffineCell.physicalSimplex,AffineCell.jacobian,referenceCellVolume,
      setIntegral_const,smul_eq_mul,mul_one] using he
  exact he'.trans (mul_comm _ _)

theorem AffineCell.jacobian_eq_abs_det_normalized (S : AffineCell) :
    S.jacobian=S.h^4*|S.frame.toLinearEquiv.toLinearMap.det| := by
  unfold AffineCell.jacobian
  change |(S.h • S.frame.toLinearEquiv.toLinearMap).det|=_
  have hdim : Module.finrank ℝ Coord=4 := by
    simp [Coord,Module.finrank_fintype_fun_eq_card]
  rw [LinearMap.det_smul,hdim,abs_mul,abs_of_nonneg (pow_nonneg S.h_nonneg 4)]

private theorem inverse_shape_matrix_bound (S : AffineCell) (C : ℝ)
    (hshape : ‖(S.frame.symm : Coord→L[ℝ] Coord)‖≤C) (i j : Fin 4) :
    |S.frame.symm.toLinearEquiv.toLinearMap.toMatrix' i j|≤C := by
  rw [LinearMap.toMatrix'_apply]
  have he : Pi.single j (1:ℝ)=refAxis j := by
    funext k
    simp [refAxis,Pi.single_apply,eq_comm]
  rw [he]
  change ‖S.frame.symm (refAxis j) i‖≤C
  calc
    _ ≤ ‖S.frame.symm (refAxis j)‖ := norm_le_pi_norm _ _
    _ ≤ ‖(S.frame.symm : Coord→L[ℝ] Coord)‖*‖refAxis j‖ :=
      (S.frame.symm : Coord→L[ℝ] Coord).le_opNorm _
    _ ≤ ‖(S.frame.symm : Coord→L[ℝ] Coord)‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (refAxis_norm_le_one j)
    _ ≤ _ := hshape

theorem AffineCell.inverse_shape_abs_det_bound (S : AffineCell) (C : ℝ) (hC : 0≤C)
    (hshape : ‖(S.frame.symm : Coord→L[ℝ] Coord)‖≤C) :
    |S.frame.symm.toLinearEquiv.toLinearMap.det|≤96*C^4 := by
  let A : Matrix4 := S.frame.symm.toLinearEquiv.toLinearMap.toMatrix'
  have hA (i j : Fin 4) : |A i j|≤C := inverse_shape_matrix_bound S C hshape i j
  have he := determinant_difference_bound A 0 C C hC hC hA
    (fun _ _ => by simpa using hC) (fun i j => by simpa using hA i j)
  rw [←LinearMap.det_toMatrix']
  change |A.det|≤96*C^4
  simpa only [Matrix.det_zero,sub_zero,show 96*C^3*C=96*C^4 by ring] using he

theorem AffineCell.scale_four_le_volume (S : AffineCell) (h : 0<S.h) (C : ℝ) (hC : 0≤C)
    (hshape : ‖(S.frame.symm : Coord→L[ℝ] Coord)‖≤C) :
    S.h^4≤(96*C^4/referenceCellVolume)*(volume : Measure Coord).real S.physicalSimplex := by
  let A := S.frame.toLinearEquiv.toLinearMap
  let B := S.frame.symm.toLinearEquiv.toLinearMap
  have hAB : A.comp B=LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact S.frame.apply_symm_apply x
  have hd : A.det*B.det=1 := by rw [←LinearMap.det_comp,hAB,LinearMap.det_id]
  have hab : |A.det| *|B.det|=1 := by rw [←abs_mul,hd,abs_one]
  have hD : 1≤96*C^4*|A.det| := by
    calc
      1=|A.det| *|B.det| := hab.symm
      _≤|A.det| *(96*C^4) := mul_le_mul_of_nonneg_left (S.inverse_shape_abs_det_bound C hC hshape)
        (abs_nonneg _)
      _=96*C^4*|A.det| := mul_comm _ _
  rw [S.volume_real_eq_jacobian h,S.jacobian_eq_abs_det_normalized]
  have hv : referenceCellVolume≠0 := referenceCellVolume_pos.ne'
  calc
    _ ≤ (96*C^4*|A.det|)*S.h^4 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hD (pow_nonneg h.le 4)
    _ = _ := by field_simp [hv] <;> ring

theorem physical_cell_sum_real_volume {Q : Type} [Fintype Q] (cell : Q→AffineCell)
    (hD : Pairwise (Disjoint on fun q => interior (cell q).physicalSimplex)) :
    (∑ q : Q,(volume : Measure Coord).real (cell q).physicalSimplex)=
      (volume : Measure Coord).real (⋃ q,(cell q).physicalSimplex) := by
  let D := fun q => (cell q).physicalSimplex
  have hmeas (q : Q) : NullMeasurableSet (D q) volume :=
    (cell q).physicalSimplex_compact.measurableSet.nullMeasurableSet
  have hdisj : Pairwise (AEDisjoint volume on D) :=
    fun q r h => affineCells_AEDisjoint _ _ (hD h)
  have hI (q : Q) : IntegrableOn (fun _ : Coord => (1:ℝ)) (D q) volume :=
    ContinuousOn.integrableOn_compact (cell q).physicalSimplex_compact continuous_const.continuousOn
  have hI' : IntegrableOn (fun _ : Coord => (1:ℝ)) (⋃ q,D q) volume :=
    integrableOn_finite_iUnion.mpr hI
  have h := integral_iUnion_ae hmeas hdisj hI'
  simpa only [tsum_fintype,setIntegral_const,smul_eq_mul,mul_one,D] using h.symm

theorem physical_cell_scales_four_le_volume {Q : Type} [Fintype Q] (cell : Q→SpacelikeCell4)
    (hD : Pairwise (Disjoint on fun q => interior (cell q).S.physicalSimplex))
    (C : ℝ) (hC : 0≤C) (hshape : ∀ q,‖((cell q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C) :
    (∑ q : Q,(cell q).S.h^4)≤
      (96*C^4/referenceCellVolume)*(volume : Measure Coord).real (⋃ q,(cell q).S.physicalSimplex) := by
  calc
    _ ≤ ∑ q : Q,(96*C^4/referenceCellVolume)*(volume : Measure Coord).real (cell q).S.physicalSimplex :=
      Finset.sum_le_sum (fun q _ => (cell q).S.scale_four_le_volume (cell q).size_pos C hC (hshape q))
    _ = _ := by
      rw [←Finset.mul_sum,physical_cell_sum_real_volume (fun q => (cell q).S) hD]

end
end SAQG.Sections.Gravity.ReggeInterpolation
