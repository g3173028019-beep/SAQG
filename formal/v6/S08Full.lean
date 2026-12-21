import S08Physical
import S08Limit
import Atlas8Automatic
import Gravity.Section08ActualMasterMetricFrame

/-! §8.5, equations normal:weak and the two directional variations.
The positive small-patch radius is fixed *before* the metric history.
A time interval follows by compactness. No branch regularizer, local
Taylor data, atlas, or convergence result is supplied as a hypothesis. -/
open Filter Set MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes GeodesicRescaled RegisteredHingeArea
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option synthInstance.maxSize 850

theorem native_metric_frame_radius (tol : ℝ) (htol : 0<tol) (half : tol≤1/2) :
    ∃ ε>0,∀ g : EdgeMetric Coord,‖g-flatPairContinuous‖<ε →
      (∀ x y,g x y=g y x) →
      Matrix.det (coordinateBilinMatrix (edgeMetricAsBilin g))<0 ∧
      ∃ J : Coord≃L[ℝ]Coord,
        ‖(J : Coord→L[ℝ]Coord)-ContinuousLinearMap.id ℝ Coord‖≤tol ∧
        ‖(J : Coord→L[ℝ]Coord)‖≤3/2 ∧ ‖(J.symm : Coord→L[ℝ]Coord)‖≤2 ∧
        g=chartPullbackEdgeMetric (J : Coord→L[ℝ]Coord) flatPairContinuous := by
  let A : EdgeMetric Coord→Matrix4 := fun g=>coordinateBilinMatrix (edgeMetricAsBilin g)
  have cA : Continuous A := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun g : EdgeMetric Coord=>g (axis i) (axis j))
    exact (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  have cD : Continuous (fun g=>Matrix.det (A g)) := cA.matrix_det
  have A0 : A flatPairContinuous=backgroundGram := actual_flat_gram_is_basis_matrix
  have t : Tendsto A (𝓝 flatPairContinuous) (𝓝 backgroundGram) := A0 ▸ cA.continuousAt
  have dn : ∀ᶠ g in 𝓝 flatPairContinuous, Matrix.det (A g) < 0 :=
    cD.continuousAt.eventually (gt_mem_nhds (by change Matrix.det (A flatPairContinuous)<0; rw [A0,backgroundGram_det]; norm_num))
  have frame := t.eventually (actual_local_metric_frame_at_arbitrary_small_tolerance tol htol)
  obtain ⟨ε,ep,stable⟩ := (Metric.eventually_nhds_iff_ball (x:=flatPairContinuous)).mp (dn.and frame)
  refine ⟨ε,ep,?_⟩
  intro g hg sym
  obtain ⟨det,F⟩ := stable g (show g∈ball flatPairContinuous ε by exact mem_ball.mpr ((dist_eq_norm g flatPairContinuous).trans_lt hg))
  have hsym : (A g).transpose=A g := by
    ext i j
    exact sym _ _
  obtain ⟨J,eq,J0,J1⟩ := F hsym
  exact ⟨det,J,J0,J1.trans (by linarith),actual_small_coordinate_frame_inverse_operator_bound J
    (J0.trans half), (actual_coordinate_bilinear_is_full g).symm.trans eq.symm⟩

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
variable [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)] [∀ n,Fintype (T n)] [∀ n,Fintype (E n)]
  [∀ n,Fintype (H n)] [∀ n,DecidableEq (H n)]

theorem native_local_full_variations
    (C : ℝ) (Cp : 0<C) (S : UniformCausalShape R)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖≤C)
    (z : ∀ n,H n→Ref 2) (hz : ∀ n h,z n h∈solid 2)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U) :
    ∃ ε>0, ∀ (G : PhysicalGeodesicHistory R) (φ : Coord→ℝ) (a : ℕ→ℝ),
      (∀ n,0≤a n) → Tendsto a atTop (𝓝 0) → (∀ n q,(R.cell n q).S.h≤a n) →
      ContDiff ℝ ∞ φ → HasCompactSupport φ → ContDiff ℝ 6 G.g →
      (∀ p,(frozenCovectorMatrix (G.g p)).det≠0) → InteriorConformingTail R φ →
      (∀ x∈U ∪ tsupport φ,‖G.g (0,x)-flatPairContinuous‖<ε) →
      ∃ τ>0,
      (∀ t,|t|≤τ→Tendsto (fun n=>G.sampledAction φ z n t) atTop (𝓝 (actualTestedContinuumAction G φ t))) ∧
      Tendsto (fun n=>iteratedDeriv 1 (G.sampledAction φ z n) 0)
        atTop (𝓝 (iteratedDeriv 1 (actualTestedContinuumAction G φ) 0)) ∧
      Tendsto (fun n=>iteratedDeriv 2 (G.sampledAction φ z n) 0)
        atTop (𝓝 (iteratedDeriv 2 (actualTestedContinuumAction G φ) 0)) := by
  classical
  by_cases ex : Nonempty (PhysicalGeodesicHistory R)
  case neg => exact ⟨1,zero_lt_one,fun G=>False.elim (ex ⟨G⟩)⟩
  obtain ⟨ref⟩ := ex
  obtain ⟨κ,kp,D,D0,fitBranch⟩ := native_registered_shape ref z hz C Cp S shape U hU scope
  obtain ⟨η,ηp,assemble⟩ := automatic_fitted_local_comparison_uniform C Cp S shape
  let tol := min η (1/2)
  have tp : 0<tol := lt_min ηp (by norm_num)
  obtain ⟨b,bp,frames⟩ := native_metric_frame_radius tol tp (min_le_right _ _)
  let ε := min κ b
  refine ⟨ε,lt_min kp bp,?_⟩
  intro G φ a a0 vanish hs smooth compact g6 nd interior small
  have c : Continuous (fun p => ‖G.g p-flatPairContinuous‖) := by
    have H := g6.continuous.dist (continuous_const (y:=flatPairContinuous))
    simpa only [dist_eq_norm] using H
  let O := {p | ‖G.g p-flatPairContinuous‖<ε}
  have op : IsOpen O := isOpen_lt c continuous_const
  obtain ⟨T₀,Tp,near⟩ := zero_scale_open_strip (hU.union compact) op small
  let τ := T₀/2
  have τp : 0<τ := half_pos Tp
  have sub : τ<T₀ := half_lt_self Tp
  have g5 : ContDiff ℝ 5 G.g := g6.of_le (by decide)
  have Γ5 : ContDiff ℝ 5 G.Γ :=
    actual_physical_Koszul_connection_C5 G.g G.Γ g6 nd G.connection_koszul
  have localFit := assemble G z φ τ τp U hU scope a a0 vanish hs compact g5 Γ5 hz interior
    tol tp.le (min_le_left _ _)
  obtain ⟨⟨K⟩,frozen⟩ := fitBranch G T₀ (fun t ht x hx =>
    (le_of_lt (show ‖G.g (t,x)-flatPairContinuous‖<ε from near t ht x (Or.inl hx))).trans
      (min_le_left _ _))
  have center (t : ℝ) (ht : t∈Icc (-T₀) T₀) (x : Coord) (hx : x∈tsupport φ) :=
    frames (G.g (t,x)) ((show ‖G.g (t,x)-flatPairContinuous‖<ε from near t ht x (Or.inr hx)).trans_le
      (min_le_right _ _)) (G.metric_symm _)
  obtain ⟨M,hM⟩ := hU.bddAbove_image smooth.continuous.abs.continuousOn
  have test (n : ℕ) (h : H n) : |φ (R.hingeSample z n h)|≤max M 0 :=
    (hM (mem_image_of_mem _ (native_anchor_mem z hz U scope n h))).trans (le_max_left _ _)
  refine ⟨τ,τp,native_weak_and_two_variations G z φ τ C (max M 0) tol τp Cp.le
    (le_max_right _ _) tp.le shape test U hU scope a a0 vanish hs smooth compact g6 nd
    (fun t ht x hx=>(center t (abs_le.mp (ht.trans sub.le)) x hx).2)
    localFit hz T₀ D D0 sub K S.maxStar S.star_bound frozen ?_⟩
  intro t ht x hx
  exact (center t (Ioo_subset_Icc_self ht) x hx).1

#print axioms native_metric_frame_radius
#print axioms native_local_full_variations
end
end SAQG.Sections.Gravity.ReggeInterpolation
