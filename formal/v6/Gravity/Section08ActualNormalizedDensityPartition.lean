import Gravity.Section08ActualNormalizedDensityJets

/-! Complete original actual density-partition chart: same chosen physical
inverse, same compact scalar test, same actual normalized metric,
literal absolute Lebesgue Jacobian and exact local cochain comparison. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric Matrix MeasureTheory AffineStar GeodesicBVP
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem ActualNormalizedLocalFields.original_actual_density_partition_chart
    {G : PhysicalGeodesicHistory R} {t : ℝ} {c : Coord} {J : Coord≃L[ℝ]Coord}
    {m D r τ : ℝ} (X : ActualNormalizedLocalFields G t c J m D r τ)
    (hg : ContDiff ℝ 2 (fun x=>G.g (t,x))) (hm : 0<m) (D0 : 0≤D)
    (hr : 0≤r) (r1 : r≤1) (low : ∀ v,(2*m)*‖v‖≤‖flatPairContinuous v‖)
    (smallChart : ‖G.Γ (t,c)‖*r≤1/4) (inv : ‖(J.symm : Coord→L[ℝ]Coord)‖≤2)
    (K B : ℝ) (K0 : 0≤K) (B0 : 0≤B) (small : 96*(2:ℝ)^3*K*r^2≤1/2000)
    (MB : ∀ y∈closedBall (0:Coord) (1/2),
      ‖G.normalizedMasterMetric t c J y-flatPairContinuous‖≤K*‖y‖^2 ∧
      ∀ v,‖fderiv ℝ (G.normalizedMasterMetric t c J) y v‖≤K*‖y‖*‖v‖)
    (S : ∀ i j : Fin 4,∀ y∈closedBall (0:Coord) 1,
      ‖fderiv ℝ (fderiv ℝ (fun x=>G.normalizedMasterMetric t c J x (axis i) (axis j))) y‖≤B)
    (u : Coord→ℝ) (cu : ContDiff ℝ ∞ u) (ku : HasCompactSupport u) (U : tsupport u⊆ball c (r/4)) :
    ∃ A : ActualDensityPartitionChart (historyCoordinateComponents G t)
        (localActualDensityErrorConstant 2 K B (1/2000)) r 1536,
      A.g'=normalizedDensityComponents G t c J ∧ A.Ψ=X.Ξ ∧ A.A=ball c (r/4) ∧
      A.w=actualNormalChartTransportTest
        (ball (0:Coord) (r/2) ∩ (G.normalizedMasterChart t c J) ⁻¹' ball c (r/4))
        (G.normalizedMasterChart t c J) u ∧ A.sourceTest=u := by
  let g := historyCoordinateComponents G t
  let h := normalizedDensityComponents G t c J
  let Ψ := X.Ξ
  let U₀ := ball c (r/4)
  let f := G.normalizedMasterChart t c J
  let V := ball (0:Coord) (r/2) ∩ f ⁻¹' U₀
  let w := actualNormalChartTransportTest V f u
  have ceq := X.actual_same_compact_test_in_chart smallChart inv u cu ku U
  change IsOpen V ∧ Ψ '' U₀=V ∧ InjOn Ψ U₀ ∧ ContDiff ℝ ∞ w ∧
    HasCompactSupport w ∧ tsupport w⊆Ψ '' tsupport u ∧ U₀.indicator (w ∘ Ψ)=u at ceq
  obtain ⟨op,img,inj,cw,kw,sw,read⟩ := ceq
  have wSupport : tsupport w⊆Ψ '' U₀ := sw.trans (image_mono U)
  have hy (x : Coord) (hx : x∈U₀) : Ψ x∈closedBall (0:Coord) (r/2) := by
    have hx' : x∈closedBall c (r/4) := ball_subset_closedBall hx
    have N : ‖x-c‖≤r/4 := mem_closedBall_iff_norm.mp hx'
    exact mem_closedBall_iff_norm.mpr (by
      rw [sub_zero]; linarith only [X.anchor x hx',N])
  have hy' (y : Coord) (he : y∈Ψ '' U₀) : y∈closedBall (0:Coord) (r/2) := by
    obtain ⟨x,hx,rfl⟩ := he
    exact hy x hx
  have P := original_actual_normalized_density_from_literal_jets G t c J K B r
    K0 B0 hr r1 small X.metricCenter X.metricSmooth MB S
  have geom : ∀ x∈U₀, ActualDensityChartOverlap g h Ψ x :=
    X.original_actual_complete_density_overlap hg hm D0 hr low (fun x hx=>(P _ (hy x hx)).1)
  have M : MeasurableSet U₀ := isOpen_ball.measurableSet
  have MV : MeasurableSet (Ψ '' U₀) := img.symm ▸ op.measurableSet
  have same (x : Coord) (hx : x∈U₀) : u x=w (Ψ x) := by
    have E := congrFun read x
    simpa only [Set.indicator_of_mem hx,Function.comp_apply] using E.symm
  have C (y : Coord) (i j : Fin 4) : ContDiffAt ℝ 2 (fun z=>h z i j) y :=
    (actual_native_components_differentiable_with_metric_order _ X.metricSmooth i j).contDiffAt
  have CG (x : Coord) (i j : Fin 4) : ContDiffAt ℝ 2 (fun z=>g z i j) x :=
    (actual_native_components_differentiable_with_metric_order _ hg i j).contDiffAt
  have iw : Integrable w := cw.continuous.integrable_of_hasCompactSupport kw
  have iu : Integrable u := cu.continuous.integrable_of_hasCompactSupport ku
  have trueI : Integrable (fun y=>w y*actualSmoothCoordinateCurvatureDensity h y) :=
    actual_compact_test_times_locally_continuous_integrable _ _ cw.continuous kw
      (fun y hy=>actual_regular_curvature_density_continuous h y (C y) (P y (hy' y (wSupport hy))).1.ne)
  have linI : Integrable (fun y=>w y*backgroundLinearizedDensity h y) :=
    actual_compact_test_times_locally_continuous_integrable _ _ cw.continuous kw
      (fun y _=>actual_background_linearized_density_continuous h y (C y))
  let L := fun x=>|(fderiv ℝ Ψ x).det|
  have AJs : Continuous L := actual_coordinate_jacobian_continuous Ψ (X.smooth.of_le (by simp))
  have jU : Integrable (fun x=>u x*L x) :=
    actual_compact_test_times_locally_continuous_integrable _ _ cu.continuous ku (fun _ _=>AJs.continuousAt)
  have jI : IntegrableOn (fun x=>L x*|w (Ψ x)|) U₀ := by
    apply jU.abs.integrableOn.congr_fun _ M
    intro x hx
    change |u x*L x|=L x*|w (Ψ x)|
    rw [abs_mul,abs_of_nonneg (abs_nonneg (fderiv ℝ Ψ x).det),same x hx,mul_comm]
  have su : Integrable (fun x=>u x*actualSmoothCoordinateCurvatureDensity g x) :=
    actual_compact_test_times_locally_continuous_integrable _ _ cu.continuous ku
      (fun x hx=>actual_regular_curvature_density_continuous g x (CG x)
        (geom x (U hx)).determinantg.self_of_nhds.ne)
  let A : ActualDensityPartitionChart g (localActualDensityErrorConstant 2 K B (1/2000)) r 1536 :=
    { g' := h
      Ψ := Ψ
      A := U₀
      w := w
      meas := M
      inj := inj
      img := MV
      geom := geom
      jacobian := fun x hx=>actual_measured_jacobian_bound_of_two Ψ x (X.tangent x hx).1
      local_error := fun y hy=>(P y (hy' y hy)).2
      idensity := trueI.integrableOn
      ilinear := linI.integrableOn
      itest := iw.integrableOn
      ipullback := iu.integrableOn.congr_fun same M
      ijacobian := jI
      support := (subset_tsupport w).trans wSupport
      original_density_integrable := su.integrableOn.congr_fun
        (fun x hx=>congrArg (fun a=>a*actualSmoothCoordinateCurvatureDensity g x) (same x hx)) M }
  exact ⟨A,rfl,rfl,rfl,rfl,read⟩

#print axioms ActualNormalizedLocalFields.original_actual_density_partition_chart
end
end SAQG.Sections.Gravity.ReggeInterpolation
