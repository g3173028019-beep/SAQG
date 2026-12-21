import Quantum.Section14CalibratedChartNoIsometry
import Quantum.Section14ChartRecentering

/-! Exact final §14 local obstruction. Recenter both actual physical
chart images by their genuine group congruences, invert the source
coordinate transition using the intrinsic positive metric, and compare
the actual normalized kinetic forms at the calibrated centers. This
proves impossibility at arbitrary represented regular points without
assuming separate curvature naturality or global chart classification. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm Topology ContDiff
open Matrix NormedSpace Filter Set
namespace SAQG.Quantum

local notation "E" => Section14ChartCoord

theorem section14NoPhysicalChartLocalIsometry (c : ℝ) (hc : c≠0)
    (s t : Set E) (f g : E → E) (h : Section14LocalChartIsometry c s t f g)
    (p : E) (hp : p∈s) : False := by
  let q := f p
  obtain ⟨r,G,hG,hr0,hr,hrExp⟩ := section14SpatialChart_has_recenter p
  obtain ⟨b,U,hU,hb0,hb,hbExp⟩ := section14CompactChart_has_recenter c hc q
  have hG' : IsUnit G.det := by rw [hG]; exact isUnit_one
  have hrp := hr.differentiableAt (by decide)
  have hMetricRp (H K : E) := section14SpatialChart_recenter_metric r G p H K hG' hrp hrExp
  have hDr : Function.Injective (fderiv ℝ r p) := by
    intro x y he
    by_contra hne
    have hz : x-y≠0 := sub_ne_zero.mpr hne
    have hD0 : fderiv ℝ r p (x-y)=0 := by rw [map_sub,he,sub_self]
    have he := hMetricRp (x-y) (x-y)
    rw [hr0,hD0,(section14PhysicalMetrics_at_calibration c hc 0).1] at he
    have hZero : section14CoordPair 0 0=0 := by
      have hB : section14SymmTraceFreeMatrix (0:E)=0 := by simpa using section14CoordMatrix_smul 0 (0:E)
      simp [section14CoordPair,hB,tripletPair]
    rw [hZero] at he
    exact (h.sourceMetricPositive p hp (x-y) hz).ne' he.symm
  have hDs : Function.Surjective (fderiv ℝ r p) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ r p).toLinearMap)).mp hDr
  let D : E ≃L[ℝ] E := (LinearEquiv.ofBijective (fderiv ℝ r p).toLinearMap ⟨hDr,hDs⟩).toContinuousLinearEquiv
  have hRD : HasFDerivAt r (D : E →L[ℝ] E) p := hrp.hasFDerivAt
  let k := hr.localInverse hRD (by decide)
  have hk0 : k 0=p := by
    have hk := hr.localInverse_apply_image hRD (by decide : (3:ℕ∞ω) ≠ 0)
    rw [hr0] at hk
    exact hk
  have hk : ContDiffAt ℝ 3 k 0 := by
    have hk' := hr.to_localInverse hRD (by decide : (3:ℕ∞ω) ≠ 0)
    simpa [hr0,k] using hk'
  have hkRight : (fun u => r (k u)) =ᶠ[𝓝 0] id := by
    have hR := (hr.hasStrictFDerivAt hRD (by decide : (3:ℕ∞ω) ≠ 0)).eventually_right_inverse
    rw [hr0] at hR
    exact hR
  have hNearK : Tendsto k (𝓝 0) (𝓝 p) := by simpa only [hk0] using hk.continuousAt.tendsto
  have hF : ContDiffAt ℝ 3 f p := (h.smooth p hp).contDiffAt (h.sourceOpen.mem_nhds hp)
  have hFK : ContDiffAt ℝ 3 (fun u => f (k u)) 0 := by
    apply ContDiffAt.comp 0 _ hk
    rw [hk0]
    exact hF
  have hNearFK : Tendsto (fun u => f (k u)) (𝓝 0) (𝓝 q) := hF.continuousAt.tendsto.comp hNearK
  let F (u : E) := b (f (k u))
  have hF0 : F 0=0 := by simp [F,hk0,q,hb0]
  have hFS : ContDiffAt ℝ 3 F 0 := by
    apply ContDiffAt.comp 0 _ hFK
    simpa only [hk0] using hb
  have hrAll : ∀ᶠ u in 𝓝 p, ContDiffAt ℝ 3 r u ∧
      ((fun v => section14SpatialChartPoint (r v)) =ᶠ[𝓝 u]
        (fun v => G*section14SpatialChartPoint v*Gᵀ)) :=
    (hr.eventually (by decide)).and (Filter.Eventually.eventually_nhds hrExp)
  have hbAll : ∀ᶠ u in 𝓝 q, ContDiffAt ℝ 3 b u ∧
      ((fun v => section14CompactChartPoint c (b v)) =ᶠ[𝓝 u]
        (fun v => U*section14CompactChartPoint c v*Uᵀ)) :=
    (hb.eventually (by decide)).and (Filter.Eventually.eventually_nhds hbExp)
  have hMetric : ∀ᶠ u in 𝓝 (0:E), ∀ H : E,
      section14SpatialChartMetric u H H=
        section14CompactChartMetric c (F u) (fderiv ℝ F u H) (fderiv ℝ F u H) := by
    filter_upwards [hkRight,(Filter.Eventually.eventually_nhds hkRight),hk.eventually (by decide),
      hNearK.eventually hrAll,hNearFK.eventually hbAll,
      hNearK.eventually (h.sourceOpen.mem_nhds hp)] with u hru hruEv hku hR hB hSu
    intro H
    have hku' := hku.differentiableAt (by decide)
    have hru' := hR.1.differentiableAt (by decide)
    have hbu' := hB.1.differentiableAt (by decide)
    have hfu' := ((h.smooth _ hSu).contDiffAt (h.sourceOpen.mem_nhds hSu)).differentiableAt (by decide)
    let X := fderiv ℝ k u H
    let Y := fderiv ℝ f (k u) X
    have hkGerm : (fun v => r (k v)) =ᶠ[𝓝 u] id := hruEv
    have hD := ((hru'.hasFDerivAt.comp u hku'.hasFDerivAt).congr_of_eventuallyEq
      hkGerm.symm).unique (hasFDerivAt_id u)
    have hDH : fderiv ℝ r (k u) X=H := DFunLike.congr_fun hD H
    have hC := (hbu'.hasFDerivAt.comp u (hfu'.hasFDerivAt.comp u hku'.hasFDerivAt)).fderiv
    have hDC : fderiv ℝ F u H=fderiv ℝ b (f (k u)) Y := DFunLike.congr_fun hC H
    have hSR := section14SpatialChart_recenter_metric r G (k u) X X hG' hru' hR.2
    have hCR := section14CompactChart_recenter_metric c b U (f (k u)) Y Y hU hbu' hB.2
    have hS0 : r (k u)=u := hru
    rw [hS0,hDH] at hSR
    calc
      _ = section14SpatialChartMetric (k u) X X := hSR
      _ = section14CompactChartMetric c (f (k u)) Y Y := h.preservesPhysicalMetric _ hSu X X
      _ = _ := by rw [hDC]; exact hCR.symm
  obtain ⟨S,hS,hOpen,hS0⟩ := eventually_nhds_iff.mp ((hFS.eventually (by decide)).and hMetric)
  exact section14NoCalibratedKineticChartIdentification c hc S F hOpen
    (fun u hu => (hS u hu).1.contDiffWithinAt) (fun u hu => (hS u hu).2) hS0 hF0

#print axioms section14NoPhysicalChartLocalIsometry
end SAQG.Quantum
