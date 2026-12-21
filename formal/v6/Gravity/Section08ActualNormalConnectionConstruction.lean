import Gravity.Section08ActualNormalMetricOperatorBounds
import Gravity.Section08ActualLorentzInverseGuard
import Gravity.Section08ActualNormalChartLocalFields

/-! Build the normal chart connection from the actual source metric
connection and the genuine inverse tangent map. Its Koszul law and
uniform smallness follow; the normal connection is not a separately
postulated smooth field. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar GeodesicBVP
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 512

def actualCoordinatePullbackConnection (J : Coord≃L[ℝ] Coord) (H Γ : Connection Coord) : Connection Coord :=
  ((ContinuousLinearMap.compL ℝ Coord Coord Coord) (J.symm : Coord→L[ℝ] Coord)).comp
    (H+Γ.bilinearComp (J : Coord→L[ℝ] Coord) (J : Coord→L[ℝ] Coord))

theorem actualCoordinatePullbackConnection_apply (J : Coord≃L[ℝ] Coord) (H Γ : Connection Coord) (u v : Coord) :
    actualCoordinatePullbackConnection J H Γ u v=J.symm (H u v+Γ (J u) (J v)) := rfl

theorem actual_coordinate_constructed_pullback_Koszul
    (f : Coord→Coord) (x : Coord) (hf : ContDiffAt ℝ 2 f x)
    (g : Coord→EdgeMetric Coord) (Γ : Coord→Connection Coord)
    (g' : Coord→EdgeMetric Coord)
    (hg : DifferentiableAt ℝ g (f x)) (hg' : DifferentiableAt ℝ g' x)
    (geq : ∀ᶠ y in 𝓝 x,g' y=chartPullbackEdgeMetric (fderiv ℝ f y) (g (f y)))
    (sym : ∀ u v,g (f x) u v=g (f x) v u) (K : MetricKoszulAt g Γ (f x))
    (J : Coord≃L[ℝ] Coord) (law : (J : Coord→L[ℝ] Coord)=fderiv ℝ f x) :
    let H := fderiv ℝ (fderiv ℝ f) x
    MetricKoszulAt g' (fun _=>actualCoordinatePullbackConnection J H (Γ (f x))) x := by
  intro H u v w
  have j (v : Coord) : fderiv ℝ f x v=J v := congrArg (fun M : Coord→L[ℝ] Coord=>M v) law.symm
  have extra (u v : Coord) : H u v=H v u := hf.isSymmSndFDerivAt (by simp) u v
  have e (u v : Coord) : g' x u v=g (f x) (J u) (J v) := by
    rw [geq.self_of_nhds,chartPullbackEdgeMetric_apply,j,j]
  have D (u v w : Coord) : fderiv ℝ g' x u v w=
      fderiv ℝ g (f x) (J u) (J v) (J w)+g (f x) (H u v) (J w)+g (f x) (J v) (H u w) := by
    simpa only [H,j] using actual_metric_pullback_direction g' g f x hf hg' hg geq u v w
  have A := K (J u) (J v) (J w)
  change 2*g' x (actualCoordinatePullbackConnection J H (Γ (f x)) u v) w=
    fderiv ℝ g' x u v w+fderiv ℝ g' x v u w-fderiv ℝ g' x w u v
  rw [D,D,D,e,actualCoordinatePullbackConnection_apply,J.apply_symm_apply,extra v u,extra w u,extra w v]
  change 2*g (f x) (Γ (f x) (J u) (J v)) (J w)=_ at A
  rw [map_add]
  change 2*(g (f x) (H u v) (J w)+g (f x) (Γ (f x) (J u) (J v)) (J w))=_
  have ee := sym (J v) (H u w)
  linarith only [A,ee]

theorem actual_normal_constructed_connection_small
    (f : Coord→Coord) (x : Coord) (hf : ContDiffAt ℝ 2 f x)
    (g : Coord→EdgeMetric Coord) (Γ : Coord→Connection Coord)
    (g' : Coord→EdgeMetric Coord)
    (hg : DifferentiableAt ℝ g (f x)) (hg' : DifferentiableAt ℝ g' x)
    (geq : ∀ᶠ y in 𝓝 x,g' y=chartPullbackEdgeMetric (fderiv ℝ f y) (g (f y)))
    (sym : ∀ u v,g (f x) u v=g (f x) v u) (K : MetricKoszulAt g Γ (f x))
    (J : Coord≃L[ℝ] Coord) (law : (J : Coord→L[ℝ] Coord)=fderiv ℝ f x)
    (m D r : ℝ) (hm : 0<m) (hD : 0≤D) (hr : 0≤r) (close : ‖g' x-flatPairContinuous‖≤m)
    (eta : ∀ v,(2*m)*‖v‖≤‖flatPairContinuous v‖)
    (dg : ∀ v,‖fderiv ℝ g' x v‖≤D*r*‖v‖) :
    ‖actualCoordinatePullbackConnection J (fderiv ℝ (fderiv ℝ f) x) (Γ (f x))‖≤((3*D)/(2*m))*r := by
  let A := actualCoordinatePullbackConnection J (fderiv ℝ (fderiv ℝ f) x) (Γ (f x))
  have low (v : Coord) : m*‖v‖≤‖g' x v‖ := by
    have N : ‖(g' x-flatPairContinuous) v‖≤m*‖v‖ :=
      ((g' x-flatPairContinuous).le_opNorm _).trans (mul_le_mul_of_nonneg_right close (norm_nonneg _))
    have E : flatPairContinuous v=g' x v-(g' x-flatPairContinuous) v := by
      change flatPairContinuous v=g' x v-(g' x v-flatPairContinuous v)
      abel
    have B := eta v
    rw [E] at B
    linarith only [B.trans ((norm_sub_le _ _).trans (add_le_add le_rfl N))]
  have H := actual_normal_Koszul_connection_operator_bound g' (fun _=>A) x m (D*r) hm (by positivity) dg low
    (actual_coordinate_constructed_pullback_Koszul f x hf g Γ g' hg hg' geq sym K J law)
  exact H.trans_eq (by ring)

#print axioms actualCoordinatePullbackConnection_apply
#print axioms actual_coordinate_constructed_pullback_Koszul
#print axioms actual_normal_constructed_connection_small
end
end SAQG.Sections.Gravity.ReggeInterpolation
