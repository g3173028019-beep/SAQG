import Gravity.Section08CanonicalCoordinateConnection
import Gravity.Section08ActualNormalizedLocalData
import Gravity.Section08ActualAtlasLocalization

/-! In the original normalized normal chart the inverse, actual metric
and both true Koszul connections produce the tensor-density overlap.
No independent density or curvature covariance is stipulated. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric Matrix AffineStar GeodesicBVP
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

def normalizedDensityComponents (G : PhysicalGeodesicHistory R) (t : ℝ) (c : Coord)
    (J : Coord≃L[ℝ]Coord) : ComponentField :=
  edgeMetricComponents (G.normalizedMasterMetric t c J)

theorem actual_native_components_differentiable_with_metric_order
    (g : Coord→EdgeMetric Coord) {k : ℕ∞ω} (C : ContDiff ℝ k g) (i j : Fin 4) :
    ContDiff ℝ k (fun x=>edgeMetricComponents g x i j) :=
  (C.clm_apply contDiff_const).clm_apply contDiff_const

theorem actual_normalized_density_metric_symmetric
    (G : PhysicalGeodesicHistory R) (t : ℝ) (c : Coord) (J : Coord≃L[ℝ]Coord) (y u v : Coord) :
    G.normalizedMasterMetric t c J y u v=G.normalizedMasterMetric t c J y v u := by
  rw [G.normalizedMasterMetric_literal_pullback]
  simp only [chartPullbackEdgeMetric_apply]
  exact G.metric_symm _ _ _

private theorem real_coordinate_det_negative_nhds (g : ComponentField) (x : Coord)
    (D : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) x) (n : (asCoordinateMatrix g x).det<0) :
    ∀ᶠ y in 𝓝 x,(asCoordinateMatrix g y).det<0 := by
  have C := (real_coordinate_det_diff g x (fun i j=>(D i j).differentiableAt (by decide))).continuousAt
  exact C (isOpen_Iio.mem_nhds (show (asCoordinateMatrix g x).det∈Iio 0 from n))

private theorem inverse_image_det_negative
    (g g' : ComponentField) (Ψ : Coord→Coord) (x : Coord)
    (surj : Function.Surjective (fderiv ℝ Ψ x))
    (pull : coordinateEdgeMetric (g x)=
      chartPullbackEdgeMetric (fderiv ℝ Ψ x) (coordinateEdgeMetric (g' (Ψ x))))
    (sign : (asCoordinateMatrix g' (Ψ x)).det<0) :
    (asCoordinateMatrix g x).det<0 := by
  let L := fderiv ℝ Ψ x
  let A := LinearEquiv.ofBijective L.toLinearMap
    ⟨LinearMap.injective_iff_surjective.mpr surj,surj⟩
  let M := coordinateTransitionMatrix A.toLinearMap
  have d : M.det≠0 := (isUnit_iff_ne_zero.mp (coordinateTransitionMatrix_unit A))
  have B : asCoordinateMatrix g x=Mᵀ * (asCoordinateMatrix g' (Ψ x)) * M := by
    apply coordinateMetric_congruence
    intro u v
    rw [pull,chartPullbackEdgeMetric_apply]
    rfl
  rw [B,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  calc
    _ = M.det^2 * (asCoordinateMatrix g' (Ψ x)).det := by ring
    _ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero d) sign

theorem ActualNormalizedLocalFields.original_actual_complete_density_overlap
    {G : PhysicalGeodesicHistory R} {t : ℝ} {c : Coord} {J : Coord≃L[ℝ]Coord} {m D r τ : ℝ}
    (X : ActualNormalizedLocalFields G t c J m D r τ)
    (hg : ContDiff ℝ 2 (fun x=>G.g (t,x)))
    (hm : 0<m) (HD : 0≤D) (hr : 0≤r)
    (low : ∀ v,(2*m)*‖v‖≤‖flatPairContinuous v‖)
    (targetSign : ∀ x∈ball c (r/4),
      (asCoordinateMatrix (normalizedDensityComponents G t c J) (X.Ξ x)).det<0) :
    ∀ x∈ball c (r/4),ActualDensityChartOverlap (historyCoordinateComponents G t)
      (normalizedDensityComponents G t c J) X.Ξ x := by
  let A := ball c (r/4)
  let N := G.normalizedMasterMetric t c J
  let g := edgeMetricComponents (fun x=>G.g (t,x))
  let h := edgeMetricComponents N
  let Ψ := X.Ξ
  let Γ' := actualChartConnectionField (G.normalizedMasterChart t c J) (fun x=>G.Γ (t,x))
  have Cs (i j : Fin 4) : ContDiff ℝ 2 (fun z=>g z i j) :=
    actual_native_components_differentiable_with_metric_order _ hg i j
  have Ct (i j : Fin 4) : ContDiff ℝ 2 (fun z=>h z i j) :=
    actual_native_components_differentiable_with_metric_order _ X.metricSmooth i j
  have Sg : (fun y=>coordinateEdgeMetric (g y))=(fun x=>G.g (t,x)) :=
    coordinateEdgeMetric_exact_reconstruct _
  have Sh : (fun y=>coordinateEdgeMetric (h y))=N :=
    coordinateEdgeMetric_exact_reconstruct _
  have Gs (y u v : Coord) : G.g (t,y) u v=G.g (t,y) v u := G.metric_symm _ _ _
  have Ns (y u v : Coord) : N y u v=N y v u := actual_normalized_density_metric_symmetric G t c J y u v
  have W (x : Coord) (hx : x∈A) : Ψ x∈closedBall (0:Coord) (r/2) := by
    rw [mem_closedBall_iff_norm,sub_zero]
    have Hx := X.anchor x (ball_subset_closedBall hx)
    have B : ‖x-c‖≤r/4 := by simpa only [mem_closedBall_iff_norm] using ball_subset_closedBall hx
    linarith only [Hx,B]
  have B := G.actual_normalized_master_chart_local_geometric_fields t c J Ψ A isOpen_ball X.smooth
    (fun x hx=>X.inverse x (ball_subset_closedBall hx)) (hg.of_le (by decide)) X.metricSmooth m D r hm HD hr
    low (fun x hx=>X.metricAxis (Ψ x) (W x hx))
  have Dg (x : Coord) (hx : x∈A) : (asCoordinateMatrix g x).det<0 :=
    inverse_image_det_negative g h Ψ x (X.tangent x hx).2
      (by
        have E : G.g (t,x)=chartPullbackEdgeMetric (fderiv ℝ Ψ x) (N (Ψ x)) :=
          (B x hx).1.self_of_nhds
        exact (congrFun Sg x).trans (E.trans (congrArg (chartPullbackEdgeMetric (fderiv ℝ Ψ x))
          (congrFun Sh (Ψ x)).symm))) (targetSign x hx)
  have Ag (x : Coord) (hx : x∈A) : MetricKoszulAt (fun y=>G.g (t,y)) (coordinateRaisedField g) x := by
    have E : coordinateRaisedField g x=G.Γ (t,x) :=
      coordinateRaisedField_eq_nativeKoszul _ (fun x=>G.Γ (t,x)) x
        (hg.differentiable (by norm_num) x) Gs (Dg x hx).ne (G.connection_koszul _ _)
    intro u v w
    rw [E]
    exact G.connection_koszul t x u v w
  have Ah (x : Coord) (hx : x∈A) : MetricKoszulAt N (coordinateRaisedField h) (Ψ x) := by
    have E : coordinateRaisedField h (Ψ x)=Γ' (Ψ x) :=
      coordinateRaisedField_eq_nativeKoszul N Γ' (Ψ x)
        (X.metricSmooth.differentiable (by norm_num) (Ψ x)) Ns (targetSign x hx).ne (B x hx).2.2.1
    intro u v w
    rw [E]
    exact (B x hx).2.2.1 u v w
  intro x hx
  let L := fderiv ℝ Ψ x
  have surj : Function.Surjective L := (X.tangent x hx).2
  refine ⟨(X.smooth.of_le (by simp)).contDiffAt,fun i j=>(Cs i j).contDiffAt,
    fun i j=>(Ct i j).contDiffAt,fun y i j=>Gs _ _ _,fun y i j=>Ns _ _ _,
    real_coordinate_det_negative_nhds g x (fun i j=>(Cs i j).contDiffAt) (Dg x hx),
    real_coordinate_det_negative_nhds h (Ψ x) (fun i j=>(Ct i j).contDiffAt) (targetSign x hx),
    ⟨LinearEquiv.ofBijective L.toLinearMap ⟨LinearMap.injective_iff_surjective.mpr surj,surj⟩,fun _=>rfl⟩,
    canonical_coordinateRaisedField_differentiable g x (fun i j=>(Cs i j).contDiffAt) (Dg x hx).ne,
    canonical_coordinateRaisedField_differentiable h (Ψ x) (fun i j=>(Ct i j).contDiffAt) (targetSign x hx).ne,?_⟩
  change ∀ᶠ z in 𝓝 x,let G := fun y=>coordinateEdgeMetric (g y)
    let G' := fun y=>coordinateEdgeMetric (h y)
    ContDiffAt ℝ 2 Ψ z ∧ DifferentiableAt ℝ G z ∧ DifferentiableAt ℝ G' (Ψ z) ∧
    (∀ᶠ q in 𝓝 z,G q=chartPullbackEdgeMetric (fderiv ℝ Ψ q) (G' (Ψ q))) ∧
    (∀ u v,G' (Ψ z) u v=G' (Ψ z) v u) ∧ Function.Injective (G' (Ψ z)) ∧
    Function.Surjective (fderiv ℝ Ψ z) ∧ MetricKoszulAt G (coordinateRaisedField g) z ∧
    MetricKoszulAt G' (coordinateRaisedField h) (Ψ z)
  rw [Sg,Sh]
  filter_upwards [isOpen_ball.mem_nhds hx] with z hz
  exact ⟨(X.smooth.of_le (by simp)).contDiffAt,hg.differentiable (by norm_num) z,
    X.metricSmooth.differentiable (by norm_num) (Ψ z),(B z hz).1,Ns _,(B z hz).2.1,
    (X.tangent z hz).2,Ag z hz,Ah z hz⟩

#print axioms ActualNormalizedLocalFields.original_actual_complete_density_overlap
end
end SAQG.Sections.Gravity.ReggeInterpolation
