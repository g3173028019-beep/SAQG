import Gravity.Section08ActualLorentzFrameReadback

/-! Apply the same frozen Lorentz frame to the actual quadratic
coordinate chart and its exact pullback jet. All estimates refer to
the true original metric and to a fixed normalized ball. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar GeodesicBVP
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 700

theorem actual_pullback_operator_bound (J : Coord→L[ℝ]Coord) (g : EdgeMetric Coord) :
    ‖chartPullbackEdgeMetric J g‖≤‖J‖^2*‖g‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [chartPullbackEdgeMetric_apply]
  calc
    _≤‖g (J u)‖*‖J v‖ := (g (J u)).le_opNorm _
    _≤(‖g‖*(‖J‖*‖u‖))*(‖J‖*‖v‖) := by
      exact mul_le_mul ((g.le_opNorm _).trans (mul_le_mul_of_nonneg_left (J.le_opNorm _) (norm_nonneg _)))
        (J.le_opNorm _) (norm_nonneg _) (by positivity)
    _=_ := by ring

theorem actual_normalized_metric_rescale_two_jets (J : Coord≃L[ℝ]Coord)
    (q : Coord→EdgeMetric Coord) (s : ℝ) (D : ℝ) (hD : 0≤D)
    (c : ContDiff ℝ 2 q)
    (hJ : ‖(J.symm : Coord→L[ℝ]Coord)‖≤2)
    (center : q 0=chartPullbackEdgeMetric (J : Coord→L[ℝ]Coord) flatPairContinuous)
    (est : ∀ y∈closedBall (0:Coord) s,‖q y-q 0‖≤D*‖y‖^2 ∧
      ∀ v,‖fderiv ℝ q y v‖≤D*‖y‖*‖v‖) :
    let g := fun y=>chartPullbackEdgeMetric (J.symm : Coord→L[ℝ]Coord) (q (J.symm y))
    ContDiff ℝ 2 g ∧ g 0=flatPairContinuous ∧
    ∀ y∈closedBall (0:Coord) (s/2),‖g y-flatPairContinuous‖≤16*D*‖y‖^2 ∧
      ∀ v,‖fderiv ℝ g y v‖≤16*D*‖y‖*‖v‖ := by
  intro g
  let M : Coord→L[ℝ]Coord := J.symm
  have cb : ContDiff ℝ 2 g := by
    apply actual_edgeMetric_C_from_smooth_axis_entries
    intro i j
    change ContDiff ℝ 2 (fun y=>q (M y) (M (axis i)) (M (axis j)))
    exact ((c.comp M.contDiff).clm_apply contDiff_const).clm_apply contDiff_const
  have C : g 0=flatPairContinuous := by
    ext u v
    change chartPullbackEdgeMetric M (q (J.symm 0)) u v=_
    rw [J.symm.map_zero,center,chartPullbackEdgeMetric_apply,chartPullbackEdgeMetric_apply]
    change flatPairContinuous (J (J.symm u)) (J (J.symm v))=_
    simp
  refine ⟨cb,C,?_⟩
  have ml (x : Coord) : ‖M x‖≤2*‖x‖ :=
    (M.le_opNorm _).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
  have pl (k : EdgeMetric Coord) : ‖chartPullbackEdgeMetric M k‖≤4*‖k‖ := by
    exact (actual_pullback_operator_bound M k).trans
      (mul_le_mul_of_nonneg_right (by calc
        ‖M‖^2≤(2:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) hJ 2
        _=4 := by norm_num) (ContinuousLinearMap.opNorm_nonneg k))
  intro y hy
  have hy' : ‖y‖≤s/2 := by simpa only [sub_zero] using mem_closedBall_iff_norm.mp hy
  have ys : M y∈closedBall (0:Coord) s := by
    rw [mem_closedBall_iff_norm,sub_zero]
    exact (ml y).trans (show 2*‖y‖≤s by linarith only [hy'])
  obtain ⟨K,L⟩ := est (M y) ys
  constructor
  · rw [←C,show g y-g 0=chartPullbackEdgeMetric M (q (M y)-q 0) by
      ext u v
      change q (M y) (M u) (M v)-q (J.symm 0) (M u) (M v)=
        q (M y) (M u) (M v)-q 0 (M u) (M v)
      rw [map_zero]]
    calc
      _≤4*‖q (M y)-q 0‖ := pl _
      _≤4*(D*(2*‖y‖)^2) := by
        exact mul_le_mul_of_nonneg_left (K.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (ml y) _) hD)) (by norm_num)
      _=_ := by ring
  · intro v
    have E : fderiv ℝ g y v=chartPullbackEdgeMetric M (fderiv ℝ q (M y) (M v)) := by
      ext u w
      rw [actual_edgeMetric_component_derivative_read g y v u w (cb.differentiable (by norm_num) y)]
      rw [chartPullbackEdgeMetric_apply,actual_edgeMetric_component_derivative_read q (M y) (M v) (M u) (M w)
        (c.differentiable (by norm_num) (M y))]
      change fderiv ℝ ((fun z=>q z (M u) (M w)) ∘ M) y v=
        fderiv ℝ (fun z=>q z (M u) (M w)) (M y) (M v)
      have fC : ContDiff ℝ 2 (fun z=>q z (M u) (M w)) :=
        (c.clm_apply contDiff_const).clm_apply contDiff_const
      have F := ((fC.differentiable (by norm_num) (M y)).hasFDerivAt.comp y M.hasFDerivAt).fderiv
      rw [F]
      rfl
    rw [E]
    calc
      _≤4*‖fderiv ℝ q (M y) (M v)‖ := pl _
      _≤4*(D*(2*‖y‖)*(2*‖v‖)) := by
        apply mul_le_mul_of_nonneg_left ((L _).trans ?_) (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (ml y) hD) (ml v) (norm_nonneg _) (by positivity)
      _=_ := by ring

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

def PhysicalGeodesicHistory.normalizedMasterChart (G : PhysicalGeodesicHistory R)
    (t : ℝ) (c : Coord) (J : Coord≃L[ℝ]Coord) : Coord→Coord :=
  quadraticMetricChart (G.Γ (t,c)) c ∘ J.symm

def PhysicalGeodesicHistory.normalizedMasterMetric (G : PhysicalGeodesicHistory R)
    (t : ℝ) (c : Coord) (J : Coord≃L[ℝ]Coord) (y : Coord) : EdgeMetric Coord :=
  chartPullbackEdgeMetric (J.symm : Coord→L[ℝ]Coord) (G.quadraticPullback t c (J.symm y))

theorem PhysicalGeodesicHistory.normalizedMasterMetric_literal_pullback (G : PhysicalGeodesicHistory R)
    (t : ℝ) (c : Coord) (J : Coord≃L[ℝ]Coord) (y : Coord) :
    G.normalizedMasterMetric t c J y=
      chartPullbackEdgeMetric (fderiv ℝ (G.normalizedMasterChart t c J) y) (G.g (t,G.normalizedMasterChart t c J y)) := by
  let f := quadraticMetricChart (G.Γ (t,c)) c
  have F := quadraticMetricChart_smooth (G.Γ (t,c)) c 1
  have e : fderiv ℝ (G.normalizedMasterChart t c J) y=
      (fderiv ℝ f (J.symm y)).comp (J.symm : Coord→L[ℝ]Coord) :=
    (((F.differentiable (by norm_num) (J.symm y)).hasFDerivAt).comp y
      (J.symm : Coord→L[ℝ]Coord).hasFDerivAt).fderiv
  rw [e]
  ext u v
  rfl

theorem PhysicalGeodesicHistory.normalizedMasterMetric_compact_bounds (G : PhysicalGeodesicHistory R)
    (K : Set NormalChartParameters) (hK : IsCompact K) (hg : ContDiff ℝ 2 G.g) (hΓ : ContDiff ℝ 2 G.Γ) :
    ∃ D≥0,∀ p∈K,∀ J : Coord≃L[ℝ]Coord,‖(J.symm : Coord→L[ℝ]Coord)‖≤2 →
      G.g p=chartPullbackEdgeMetric (J : Coord→L[ℝ]Coord) flatPairContinuous →
      let N := G.normalizedMasterMetric p.1 p.2 J
      ContDiff ℝ 2 N ∧ N 0=flatPairContinuous ∧
      ∀ y∈closedBall (0:Coord) (1/2),‖N y-flatPairContinuous‖≤D*‖y‖^2 ∧
        ∀ v,‖fderiv ℝ N y v‖≤D*‖y‖*‖v‖ := by
  obtain ⟨D,D0,F⟩ := G.actual_normal_metric_uniform_operator_bounds K hK hg hΓ
  refine ⟨16*D,by positivity,?_⟩
  intro p hp J j m
  have C : ContDiff ℝ 2 (G.quadraticPullback p.1 p.2) := by
    apply actual_edgeMetric_C_from_smooth_axis_entries
    intro u v
    exact (G.quadraticPullback_joint_component_C2 (axis u) (axis v) hg hΓ).comp
      (contDiff_const.prodMk contDiff_id)
  have E := G.quadraticPullback_center_metric p.1 p.2
  exact actual_normalized_metric_rescale_two_jets J (G.quadraticPullback p.1 p.2) 1 D D0 C j
    (E.trans m) (by simpa only [E] using F p hp)

#print axioms actual_pullback_operator_bound
#print axioms actual_normalized_metric_rescale_two_jets
#print axioms PhysicalGeodesicHistory.normalizedMasterMetric_literal_pullback
#print axioms PhysicalGeodesicHistory.normalizedMasterMetric_compact_bounds
end
end SAQG.Sections.Gravity.ReggeInterpolation
