import Gravity.Section08ActualNormalSecondJet

/-! The true compact normalized normal charts have a uniform second
spatial metric derivative, even when the chosen Lorentz center frame
varies from chart to chart. Only a bounded inverse frame is needed;
no smooth selection of frame in chart center is imposed. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar GeodesicBVP
open scoped Topology ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 670

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

private abbrev MasterLinearControl := NormalChartParameters × (Coord→L[ℝ]Coord)

private def actualMasterJetAxis (G : PhysicalGeodesicHistory R) (i j : Fin 4)
    (z : MasterLinearControl×Coord) : ℝ :=
  ∑ a : Fin 4,∑ b : Fin 4,
    (z.1.2 (axis i)) a*(z.1.2 (axis j)) b*
      G.quadraticPullbackEval z.1.1.1 z.1.1.2 (z.1.2 z.2) (axis a) (axis b)

private theorem actualMasterJetAxis_smooth (G : PhysicalGeodesicHistory R)
    (hg : ContDiff ℝ 2 G.g) (hΓ : ContDiff ℝ 2 G.Γ) (i j : Fin 4) :
    ContDiff ℝ 2 (actualMasterJetAxis G i j) := by
  unfold actualMasterJetAxis
  have cL : ContDiff ℝ 2 (fun q : MasterLinearControl×Coord=>q.1.2) := contDiff_fst.snd
  have cA (i a : Fin 4) : ContDiff ℝ 2 (fun q : MasterLinearControl×Coord=>(q.1.2 (axis i)) a) :=
    (ContinuousLinearMap.proj a : Coord→L[ℝ]ℝ).contDiff.comp (cL.clm_apply contDiff_const)
  have cY : ContDiff ℝ 2 (fun q : MasterLinearControl×Coord=>(q.1.1,q.1.2 q.2)) :=
    contDiff_fst.fst.prodMk (cL.clm_apply contDiff_snd)
  apply ContDiff.sum
  intro a _
  apply ContDiff.sum
  intro b _
  exact ((cA i a).mul (cA j b)).mul
    ((G.quadraticPullback_joint_component_C2 (axis a) (axis b) hg hΓ).comp cY)

private theorem actualMasterJetAxis_read (G : PhysicalGeodesicHistory R)
    (p : NormalChartParameters) (J : Coord≃L[ℝ]Coord) (i j : Fin 4) :
    (fun x=>actualMasterJetAxis G i j ((p,(J.symm : Coord→L[ℝ]Coord)),x))=
      (fun x=>G.normalizedMasterMetric p.1 p.2 J x (axis i) (axis j)) := by
  funext x
  let g := G.quadraticPullback p.1 p.2 (J.symm x)
  change _=g (J.symm (axis i)) (J.symm (axis j))
  rw [actual_edgeMetric_axis_polarization g]
  rfl

theorem PhysicalGeodesicHistory.actual_normalized_master_uniform_axis_second
    (G : PhysicalGeodesicHistory R) (K : Set NormalChartParameters) (compact : IsCompact K)
    (hg : ContDiff ℝ 2 G.g) (hΓ : ContDiff ℝ 2 G.Γ) :
    ∃ B≥0,∀ p∈K,∀ J : Coord≃L[ℝ]Coord,‖(J.symm : Coord→L[ℝ]Coord)‖≤2 →
      ∀ i j : Fin 4,∀ y∈closedBall (0:Coord) 1,
        ‖fderiv ℝ (fderiv ℝ (fun x=>G.normalizedMasterMetric p.1 p.2 J x (axis i) (axis j))) y‖≤B := by
  let K' : Set MasterLinearControl := K×ˢclosedBall (0:Coord→L[ℝ]Coord) 2
  have hK' : IsCompact K' := compact.prod (isCompact_closedBall _ _)
  have A (ij : Fin 4×Fin 4) := actual_compact_parameters_scalar_spatial_second_jet (actualMasterJetAxis G ij.1 ij.2)
    (actualMasterJetAxis_smooth G hg hΓ ij.1 ij.2) K' hK' 1
  choose D hD O using A
  refine ⟨∑ ij : Fin 4×Fin 4,D ij,Finset.sum_nonneg (fun ij _=>hD ij),?_⟩
  intro p hp J normJ i j y hy
  let M : Coord→L[ℝ]Coord := J.symm
  have hex : (p,M)∈K' := ⟨hp,by rw [mem_closedBall_iff_norm,sub_zero]; exact normJ⟩
  have S := O (i,j) (p,M) hex y hy
  rw [←actualMasterJetAxis_read G p J i j]
  exact S.trans (Finset.single_le_sum (f:=D) (fun ij _=>hD ij) (Finset.mem_univ (i,j)))

theorem actual_metric_jet_drift_for_arbitrary_tangents (g : Coord→EdgeMetric Coord) (C : ContDiff ℝ 1 g)
    (V : Set Coord) (D : ℝ) (D0 : 0≤D)
    (axisDrift : ∀ i j : Fin 4,∀ x∈V,∀ y∈V,
      ‖fderiv ℝ (fun z=>g z (axis i) (axis j)) y-fderiv ℝ (fun z=>g z (axis i) (axis j)) x‖≤D*‖y-x‖) :
    ∀ u v,∀ x∈V,∀ y∈V,
      ‖fderiv ℝ (fun z=>g z u v) y-fderiv ℝ (fun z=>g z u v) x‖≤(16*D)*‖y-x‖*‖u‖*‖v‖ := by
  intro u v x hx y hy
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  change ‖fderiv ℝ (fun z=>g z u v) y w-fderiv ℝ (fun z=>g z u v) x w‖≤_
  have xD := C.differentiable (by norm_num) x
  have yD := C.differentiable (by norm_num) y
  rw [←actual_edgeMetric_component_derivative_read g y w u v yD,←actual_edgeMetric_component_derivative_read g x w u v xD]
  let A := fderiv ℝ g y w-fderiv ℝ g x w
  have AN : ‖A‖≤16*(D*‖y-x‖*‖w‖) := by
    apply actual_edgeMetric_le_of_all_coordinate_entries _ _ (by positivity)
    intro i j
    change |fderiv ℝ g y w (axis i) (axis j)-fderiv ℝ g x w (axis i) (axis j)|≤_
    rw [actual_edgeMetric_component_derivative_read g y w _ _ yD,actual_edgeMetric_component_derivative_read g x w _ _ xD,
      ←Real.norm_eq_abs]
    exact (((fderiv ℝ (fun z=>g z (axis i) (axis j)) y-fderiv ℝ (fun z=>g z (axis i) (axis j)) x).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (axisDrift i j x hx y hy) (norm_nonneg _)))
  change ‖A u v‖≤_
  exact (((A u).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right AN (norm_nonneg _))) (norm_nonneg _))).trans_eq (by ring)

#print axioms PhysicalGeodesicHistory.actual_normalized_master_uniform_axis_second
#print axioms actual_metric_jet_drift_for_arbitrary_tangents
end
end SAQG.Sections.Gravity.ReggeInterpolation
