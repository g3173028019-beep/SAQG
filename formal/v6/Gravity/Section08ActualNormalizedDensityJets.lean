import Gravity.Section08ActualDensityCompactIntegrals
import Gravity.Section08ActualNormalizedSecondJetUniform

/-! The registered actual normalized metrics provide their own strict
Lorentz determinant and the quadratic remainder with the original flat
cochain. The constants are uniform on the common compact chart controls. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric MeasureTheory Matrix AffineStar
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

private theorem actual_background_entries_le_one (i j : Fin 4) : |backgroundGram i j|≤1 := by
  rw [backgroundGram_apply]
  fin_cases i <;> fin_cases j <;> norm_num [lorentz,d4,axis,tilt]

private theorem actual_metric_axis_read_abs (M : EdgeMetric Coord) (i j : Fin 4) :
    |M (axis i) (axis j)|≤‖M‖ := by
  rw [←Real.norm_eq_abs]
  exact ((M (axis i)).le_opNorm (axis j)).trans
    ((mul_le_mul_of_nonneg_right ((M.le_opNorm (axis i)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (actual_coordinate_axis_unit_le i))) (norm_nonneg _)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (actual_coordinate_axis_unit_le j)))

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem original_actual_normalized_density_from_literal_jets
    (G : PhysicalGeodesicHistory R) (t : ℝ) (c : Coord) (J : Coord≃L[ℝ]Coord)
    (D B r : ℝ) (D0 : 0≤D) (B0 : 0≤B) (r0 : 0≤r) (r1 : r≤1)
    (small : 96*(2:ℝ)^3*D*r^2≤1/2000)
    (M0 : G.normalizedMasterMetric t c J 0=flatPairContinuous)
    (MC : ContDiff ℝ 2 (G.normalizedMasterMetric t c J))
    (MB : ∀ y∈closedBall (0:Coord) (1/2),
      ‖G.normalizedMasterMetric t c J y-flatPairContinuous‖≤D*‖y‖^2 ∧
      ∀ v,‖fderiv ℝ (G.normalizedMasterMetric t c J) y v‖≤D*‖y‖*‖v‖)
    (S : ∀ i j : Fin 4,∀ y∈closedBall (0:Coord) 1,
      ‖fderiv ℝ (fderiv ℝ (fun x=>G.normalizedMasterMetric t c J x (axis i) (axis j))) y‖≤B) :
    ∀ y∈closedBall (0:Coord) (r/2),
      (asCoordinateMatrix (normalizedDensityComponents G t c J) y).det<0 ∧
      |actualSmoothCoordinateCurvatureDensity (normalizedDensityComponents G t c J) y-
        backgroundLinearizedDensity (normalizedDensityComponents G t c J) y|≤
        localActualDensityErrorConstant 2 D B (1/2000)*r^2 := by
  let N := G.normalizedMasterMetric t c J
  let g := normalizedDensityComponents G t c J
  intro y hy
  have Yn : ‖y‖≤r/2 := by simpa only [mem_closedBall_iff_norm,sub_zero] using hy
  have Y : ‖y‖≤r := by linarith only [Yn,r0]
  have hr2 : ‖y‖^2≤r^2 := by nlinarith only [Y,norm_nonneg y,r0]
  have K := MB y (closedBall_subset_closedBall (by linarith only [r1]) hy)
  have C : (g 0 : Matrix4)=backgroundGram := by
    ext i j
    change N 0 (axis i) (axis j)=_
    rw [show N 0=flatPairContinuous from M0,backgroundGram_apply]
    rfl
  have sym (x : Coord) (i j : Fin 4) : g x i j=g x j i :=
    actual_normalized_density_metric_symmetric G t c J x _ _
  have C0 (i j : Fin 4) : |g 0 i j|≤1 := by
    rw [C]
    exact actual_background_entries_le_one i j
  have close (i j : Fin 4) : |g y i j-g 0 i j|≤D*r^2 := by
    have E : g y i j-g 0 i j=(N y-flatPairContinuous) (axis i) (axis j) := by
      change N y (axis i) (axis j)-N 0 (axis i) (axis j)=_
      rw [show N 0=flatPairContinuous from M0]
      rfl
    rw [E]
    exact (actual_metric_axis_read_abs _ i j).trans (K.1.trans (mul_le_mul_of_nonneg_left hr2 D0))
  have Cy (i j : Fin 4) : |g y i j|≤2 := by
    have D1 : D*r^2≤1 := by norm_num at small; nlinarith only [small]
    calc
      _=|(g y i j-g 0 i j)+g 0 i j| := by congr 1; ring
      _≤|g y i j-g 0 i j|+|g 0 i j| := abs_add_le _ _
      _≤2 := by linarith only [close i j,C0 i j,D1]
  have first (a i j : Fin 4) : |actualFirstSpatialMetricJet g y a i j|≤D*r := by
    rw [show actualFirstSpatialMetricJet g y a i j=
      fderiv ℝ N y (axis a) (axis i) (axis j) from
        native_metric_component_derivative N y (MC.differentiable (by norm_num) y) a i j]
    refine (actual_metric_axis_read_abs _ i j).trans ((K.2 (axis a)).trans ?_)
    exact (mul_le_of_le_one_right (by positivity) (actual_coordinate_axis_unit_le a)).trans
      (mul_le_mul_of_nonneg_left Y D0)
  have sec (a b i j : Fin 4) : |actualSecondSpatialMetricJet g y a b i j|≤B := by
    let f := fun x=>N x (axis i) (axis j)
    let E := ContinuousLinearMap.apply ℝ ℝ (axis b)
    have cf : ContDiff ℝ 2 f := actual_native_components_differentiable_with_metric_order N MC i j
    have hf := ((cf.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiable (by norm_num) y)
    have F := (E.hasFDerivAt.comp y hf.hasFDerivAt).fderiv
    have V : actualSecondSpatialMetricJet g y a b i j=
        fderiv ℝ (fderiv ℝ f) y (axis a) (axis b) :=
      congrArg (fun k : Coord→L[ℝ]ℝ=>k (axis a)) F
    rw [V,←Real.norm_eq_abs]
    have hs := S i j y (closedBall_subset_closedBall (by linarith only [r1]) hy)
    exact (((fderiv ℝ (fderiv ℝ f) y (axis a)).le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (actual_coordinate_axis_unit_le b))).trans
      (((fderiv ℝ (fderiv ℝ f) y).le_opNorm (axis a)).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (actual_coordinate_axis_unit_le a)).trans hs))
  have cd : |(asCoordinateMatrix g y).det-backgroundGram.det|≤1/2000 := by
    have E := determinant_difference_bound (g y : Matrix4) (g 0 : Matrix4) 2 (D*r^2)
      (by norm_num) (by positivity) Cy (fun i j=>(C0 i j).trans (by norm_num)) close
    rw [C] at E
    exact E.trans (by simpa only [mul_assoc] using small)
  refine ⟨?_,?_⟩
  · change (asCoordinateMatrix g y).det<0
    rw [backgroundGram_det] at cd
    linarith only [(abs_le.mp cd).2]
  · exact actual_local_density_error_exact_cochain_center g y 2 D B (1/2000) r
      (by norm_num) D0 B0 (by norm_num) r0 sym C (by rw [backgroundGram_det]; norm_num)
      small (fun i j=>(C0 i j).trans (by norm_num)) Cy close first sec

#print axioms original_actual_normalized_density_from_literal_jets
end
end SAQG.Sections.Gravity.ReggeInterpolation
