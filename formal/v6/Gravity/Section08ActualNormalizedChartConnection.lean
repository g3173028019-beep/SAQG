import Gravity.Section08ActualNormalizedInverse
import Gravity.Section08ActualPhysicalCurveCollar

/-! A single globally named but locally genuine normalized chart field.
On the exact working collar, the source metric is the inverse pullback,
the computed normal metric is nondegenerate, and the same source
connection transforms through the genuine Hessian into a Koszul
connection with a quantitative O(r) norm. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar GeodesicBVP
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 700

def actualChartConnectionField (f : Coord→Coord) (Γ : Coord→Connection Coord) (y : Coord) : Connection Coord := by
  classical
  exact if h : Function.Bijective (fderiv ℝ f y) then
    actualCoordinatePullbackConnection
      ((LinearEquiv.ofBijective (fderiv ℝ f y).toLinearMap h).toContinuousLinearEquiv)
      (fderiv ℝ (fderiv ℝ f) y) (Γ (f y)) else 0

theorem actualChartConnectionField_at_regular (f : Coord→Coord) (Γ : Coord→Connection Coord) (y : Coord)
    (h : Function.Bijective (fderiv ℝ f y)) :
    actualChartConnectionField f Γ y=
      actualCoordinatePullbackConnection
        ((LinearEquiv.ofBijective (fderiv ℝ f y).toLinearMap h).toContinuousLinearEquiv)
        (fderiv ℝ (fderiv ℝ f) y) (Γ (f y)) := by
  classical
  rw [actualChartConnectionField,dite_eq_left h]

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem PhysicalGeodesicHistory.actual_normalized_master_chart_local_geometric_fields
    (G : PhysicalGeodesicHistory R) (t : ℝ) (c : Coord) (J : Coord≃L[ℝ]Coord)
    (Ξ : Coord→Coord) (V : Set Coord) (op : IsOpen V)
    (cΞ : ContDiff ℝ ∞ Ξ) (eq : ∀ x∈V,G.normalizedMasterChart t c J (Ξ x)=x)

    (source : ContDiff ℝ 1 (fun x=>G.g (t,x)))
    (target : ContDiff ℝ 2 (G.normalizedMasterMetric t c J))
    (m D r : ℝ) (hm : 0<m) (D0 : 0≤D) (r0 : 0≤r)
    (low : ∀ v,(2*m)*‖v‖≤‖flatPairContinuous v‖)
    (bounds : ∀ x∈V,
      ‖G.normalizedMasterMetric t c J (Ξ x)-flatPairContinuous‖≤m ∧
      ∀ v,‖fderiv ℝ (G.normalizedMasterMetric t c J) (Ξ x) v‖≤D*r*‖v‖) :
    let N := G.normalizedMasterMetric t c J
    let Γ := actualChartConnectionField (G.normalizedMasterChart t c J) (fun x=>G.Γ (t,x))
    ∀ x∈V,
      (∀ᶠ z in 𝓝 x,G.g (t,z)=chartPullbackEdgeMetric (fderiv ℝ Ξ z) (N (Ξ z))) ∧
      Function.Injective (N (Ξ x)) ∧ MetricKoszulAt N Γ (Ξ x) ∧ ‖Γ (Ξ x)‖≤(3*D/(2*m))*r := by
  intro N Γ x hx
  let f := G.normalizedMasterChart t c J
  have fs : ContDiff ℝ ∞ f :=
    (quadraticMetricChart_smooth _ _ _).comp (J.symm : Coord→L[ℝ]Coord).contDiff
  have ni (z : Coord) (hz : z∈V) :
      (fderiv ℝ f (Ξ z)).comp (fderiv ℝ Ξ z)=ContinuousLinearMap.id ℝ Coord := by
    have dc := (fs.differentiable (by simp) (Ξ z)).hasFDerivAt.comp z (cΞ.differentiable (by simp) z).hasFDerivAt
    have E : (f ∘ Ξ)=ᶠ[𝓝 z] id := by
      filter_upwards [op.mem_nhds hz] with w hw
      exact eq w hw
    exact (dc.congr_of_eventuallyEq E.symm).unique (hasFDerivAt_id z)
  have nil (z : Coord) (hz : z∈V) (u : Coord) :
      fderiv ℝ f (Ξ z) (fderiv ℝ Ξ z u)=u :=
    congrArg (fun L : Coord→L[ℝ]Coord=>L u) (ni z hz)
  have sx : Function.Surjective (fderiv ℝ f (Ξ x)) :=
    fun v=>⟨fderiv ℝ Ξ x v,nil x hx v⟩
  have bx : Function.Bijective (fderiv ℝ f (Ξ x)) :=
    ⟨LinearMap.injective_iff_surjective.mpr sx,sx⟩
  let A := (LinearEquiv.ofBijective (fderiv ℝ f (Ξ x)).toLinearMap bx).toContinuousLinearEquiv
  let d := fderiv ℝ f (Ξ x)
  have law : (A : Coord→L[ℝ]Coord)=d := rfl
  have ni' : ∀ᶠ z in 𝓝 x,G.g (t,z)=chartPullbackEdgeMetric (fderiv ℝ Ξ z) (N (Ξ z)) := by
    filter_upwards [op.mem_nhds hx] with z hz
    change G.g (t,z)=chartPullbackEdgeMetric (fderiv ℝ Ξ z) (G.normalizedMasterMetric t c J (Ξ z))
    rw [G.normalizedMasterMetric_literal_pullback]
    ext u v
    rw [chartPullbackEdgeMetric_apply,chartPullbackEdgeMetric_apply]
    change G.g (t,z) u v=G.g (t,f (Ξ z)) (fderiv ℝ f (Ξ z) (fderiv ℝ Ξ z u))
      (fderiv ℝ f (Ξ z) (fderiv ℝ Ξ z v))
    rw [nil z hz,nil z hz,show f (Ξ z)=z from eq z hz]
  have ND : Function.Injective (N (Ξ x)) := by
    intro u v he
    have z : N (Ξ x) (u-v)=0 := by rw [map_sub,he,sub_self]
    have E : flatPairContinuous (u-v)=N (Ξ x) (u-v)-(N (Ξ x)-flatPairContinuous) (u-v) := by
      change flatPairContinuous (u-v)=N (Ξ x) (u-v)-(N (Ξ x) (u-v)-flatPairContinuous (u-v))
      abel
    have Z := low (u-v)
    rw [E,z,zero_sub,norm_neg] at Z
    have U := Z.trans (((N (Ξ x)-flatPairContinuous).le_opNorm (u-v)).trans
      (mul_le_mul_of_nonneg_right (bounds x hx).1 (norm_nonneg _)))
    have H : ‖u-v‖≤0 := nonpos_of_mul_nonpos_right (show m*‖u-v‖≤0 by linarith only [U]) hm
    exact sub_eq_zero.mp (norm_le_zero_iff.mp H)
  have se : Γ (Ξ x)=actualCoordinatePullbackConnection A (fderiv ℝ (fderiv ℝ f) (Ξ x)) (G.Γ (t,f (Ξ x))) :=
    actualChartConnectionField_at_regular f (fun z=>G.Γ (t,z)) (Ξ x) bx
  let g := fun y=>G.g (t,y)
  let C := fun y=>G.Γ (t,y)
  have hf : ContDiffAt ℝ 2 f (Ξ x) := (fs.of_le (by simp)).contDiffAt
  have sg : DifferentiableAt ℝ g (f (Ξ x)) := source.differentiable (by norm_num) _
  have tg : DifferentiableAt ℝ N (Ξ x) := target.differentiable (by norm_num) _
  have pull : ∀ᶠ y in 𝓝 (Ξ x),N y=chartPullbackEdgeMetric (fderiv ℝ f y) (g (f y)) :=
    Eventually.of_forall (G.normalizedMasterMetric_literal_pullback t c J)
  have sym (u v : Coord) : g (f (Ξ x)) u v=g (f (Ξ x)) v u := G.metric_symm _ _ _
  have K : MetricKoszulAt g C (f (Ξ x)) := G.connection_koszul _ _
  have MK := actual_coordinate_constructed_pullback_Koszul f (Ξ x) hf g C N sg tg pull sym K A law
  have cb := actual_normal_constructed_connection_small f (Ξ x) hf g C N sg tg pull sym K A law
    m D r hm D0 r0 (bounds x hx).1 low (bounds x hx).2
  refine ⟨ni',ND,?_,?_⟩
  · intro u v w
    change 2*N (Ξ x) (Γ (Ξ x) u v) w=_
    rw [se]
    exact MK u v w
  · rw [se]
    exact cb

#print axioms actualChartConnectionField_at_regular
#print axioms PhysicalGeodesicHistory.actual_normalized_master_chart_local_geometric_fields
end
end SAQG.Sections.Gravity.ReggeInterpolation
