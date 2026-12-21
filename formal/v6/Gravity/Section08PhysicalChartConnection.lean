import Gravity.ReggeChartVelocityBound
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! §8.5 normal-coordinate recharting along the original short geodesic
edge. The connection transformation is derived from two Koszul formulae
for the one metric and the genuine differentiated chart pullback. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Filter Set GeodesicBVP GeodesicEdge
open scoped Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 1100000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def MetricKoszulAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E→EdgeMetric E) (Γ : E→Connection E) (x : E) : Prop :=
  ∀ u v w,2*g x (Γ x u v) w=
    fderiv ℝ g x u v w+fderiv ℝ g x v u w-fderiv ℝ g x w u v

/-- The three product/chain-rule terms for the real pullback metric, in
true coordinate directions, not a proposed transformation for Γ. -/
theorem actual_metric_pullback_direction
    (g : X→EdgeMetric X) (g' : Y→EdgeMetric Y) (Ψ : X→Y) (x : X)
    (hΨ : ContDiffAt ℝ 2 Ψ x) (hg : DifferentiableAt ℝ g x)
    (hg' : DifferentiableAt ℝ g' (Ψ x))
    (hmetric : ∀ᶠ z in 𝓝 x,g z=chartPullbackEdgeMetric (fderiv ℝ Ψ z) (g' (Ψ z)))
    (a b c : X) :
    fderiv ℝ g x a b c =
      fderiv ℝ g' (Ψ x) (fderiv ℝ Ψ x a) (fderiv ℝ Ψ x b) (fderiv ℝ Ψ x c) +
      g' (Ψ x) (fderiv ℝ (fderiv ℝ Ψ) x a b) (fderiv ℝ Ψ x c) +
      g' (Ψ x) (fderiv ℝ Ψ x b) (fderiv ℝ (fderiv ℝ Ψ) x a c) := by
  let J := fderiv ℝ Ψ x
  let T := fderiv ℝ (fderiv ℝ Ψ) x
  let P : ℝ→X := fun s=>x+s • a
  have P0 : P 0=x := by simp [P]
  have HP : HasDerivAt P a 0 := by
    simpa [P] using ((hasDerivAt_id (0:ℝ)).smul_const a).const_add x
  have HΨ : HasDerivAt (fun s=>Ψ (P s)) (J a) 0 := by
    have HH := (hΨ.differentiableAt (by norm_num : (2:ℕ∞ω)≠0)).hasFDerivAt
    change HasFDerivAt Ψ J x at HH
    rw [← P0] at HH
    exact HH.comp_hasDerivAt 0 HP
  have HG : HasDerivAt (fun s=>g' (Ψ (P s))) (fderiv ℝ g' (Ψ x) (J a)) 0 := by
    have HH : HasFDerivAt g' (fderiv ℝ g' (Ψ x)) (Ψ (P 0)) := by
      rw [P0]
      exact hg'.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (0:ℝ) (l:=g')
      (l' := fderiv ℝ g' (Ψ x)) (f := fun s : ℝ=>Ψ (P s)) HH HΨ
  have HD : HasDerivAt (fun s=>fderiv ℝ Ψ (P s)) (T a) 0 := by
    have HH := (hΨ.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiableAt
      (by norm_num : (1:ℕ∞ω)≠0)
    have HH' : HasFDerivAt (fderiv ℝ Ψ) T (P 0) := by rw [P0]; exact HH.hasFDerivAt
    exact HH'.comp_hasDerivAt 0 HP
  have HB : HasDerivAt (fun s=>fderiv ℝ Ψ (P s) b) (T a b) 0 := by
    have H := HD.clm_apply (hasDerivAt_const 0 b)
    simpa using H
  have HC : HasDerivAt (fun s=>fderiv ℝ Ψ (P s) c) (T a c) 0 := by
    have H := HD.clm_apply (hasDerivAt_const 0 c)
    simpa using H
  have HH := (HG.clm_apply HB).clm_apply HC
  have HF : HasDerivAt (fun s=>g (P s) b c) (fderiv ℝ g x a b c) 0 := by
    have HH : HasFDerivAt g (fderiv ℝ g x) (P 0) := by rw [P0]; exact hg.hasFDerivAt
    have A : HasDerivAt (fun s=>g (P s)) (fderiv ℝ g x a) 0 :=
      HasFDerivAt.comp_hasDerivAt (0:ℝ) (l:=g) (l':=fderiv ℝ g x) (f:=P) HH HP
    have B : HasDerivAt (fun s=>g (P s) b) (fderiv ℝ g x a b) 0 := by
      simpa only [map_zero,add_zero] using A.clm_apply (hasDerivAt_const 0 b)
    simpa only [map_zero,add_zero] using B.clm_apply (hasDerivAt_const 0 c)
  have hContinuousP : Tendsto P (𝓝 (0:ℝ)) (𝓝 x) := by
    have H : Tendsto P (𝓝 (0:ℝ)) (𝓝 (P 0)) := HP.continuousAt.tendsto
    rwa [P0] at H
  have E : (fun s=>g (P s) b c)=ᶠ[𝓝 (0:ℝ)]
      (fun s=>g' (Ψ (P s)) (fderiv ℝ Ψ (P s) b) (fderiv ℝ Ψ (P s) c)) := by
    filter_upwards [hContinuousP.eventually hmetric] with s HS
    rw [HS,chartPullbackEdgeMetric_apply]
  have H := HF.unique (HH.congr_of_eventuallyEq E)
  have ae (A B : Y→L[ℝ] ℝ) (z : Y) : (A+B) z=A z+B z := rfl
  simpa only [P0,J,T,ae] using H

/-- The two actual metric connections satisfy the exact signed geodesic
chart law. Local invertibility and nondegeneracy are genuine geometric
hypotheses; the law itself is not an additional transport premise. -/
theorem actual_koszul_geodesic_chart_law
    (g : X→EdgeMetric X) (g' : Y→EdgeMetric Y) (Γ : X→Connection X) (Γ' : Y→Connection Y)
    (Ψ : X→Y) (x : X) (hΨ : ContDiffAt ℝ 2 Ψ x)
    (hg : DifferentiableAt ℝ g x) (hg' : DifferentiableAt ℝ g' (Ψ x))
    (hmetric : ∀ᶠ z in 𝓝 x,g z=chartPullbackEdgeMetric (fderiv ℝ Ψ z) (g' (Ψ z)))
    (hS : ∀ u v,g' (Ψ x) u v=g' (Ψ x) v u)
    (hND : Function.Injective (g' (Ψ x)))
    (hJ : Function.Surjective (fderiv ℝ Ψ x))
    (K : MetricKoszulAt g Γ x) (K' : MetricKoszulAt g' Γ' (Ψ x))
    (u v : X) :
    fderiv ℝ Ψ x (Γ x u v) =
      fderiv ℝ (fderiv ℝ Ψ) x u v+Γ' (Ψ x) (fderiv ℝ Ψ x u) (fderiv ℝ Ψ x v) := by
  let J := fderiv ℝ Ψ x
  let T := fderiv ℝ (fderiv ℝ Ψ) x
  let M := g' (Ψ x)
  have metricEval (a b : X) : g x a b=M (J a) (J b) := by
    rw [hmetric.self_of_nhds,chartPullbackEdgeMetric_apply]
  have hs (a b : X) : T a b=T b a := hΨ.isSymmSndFDerivAt (by simp) _ _
  have D (a b c : X) :
      fderiv ℝ g x a b c =
        fderiv ℝ g' (Ψ x) (J a) (J b) (J c)+M (T a b) (J c)+M (J b) (T a c) :=
    actual_metric_pullback_direction g g' Ψ x hΨ hg hg' hmetric a b c
  apply hND
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := hJ z
  change M (J (Γ x u v)) (J w)=M (T u v+Γ' (Ψ x) (J u) (J v)) (J w)
  have A := K u v w
  rw [metricEval,D,D,D] at A
  have B := K' (J u) (J v) (J w)
  rw [map_add]
  change M (J (Γ x u v)) (J w)=M (T u v) (J w)+M (Γ' (Ψ x) (J u) (J v)) (J w)
  have Hsym : M (J v) (T u w)=M (T u w) (J v) := hS _ _
  change 2*M (Γ' (Ψ x) (J u) (J v)) (J w)=_ at B
  rw [hs v u,hs w u,hs w v,Hsym] at A
  linarith only [A,B]

variable [CompleteSpace X]

/-- Literal consequence on the actual source BVP curve. Requires
one locally common metric, not an unverified connection relation on
the path or an identification of independently signed lengths. -/
theorem actual_edge_koszul_connection_covariance (D : EdgeTube X) (D' : EdgeTube Y)
    (g : X→EdgeMetric X) (g' : Y→EdgeMetric Y) (Ψ : X→Y) (hΨ : ContDiff ℝ 2 Ψ)
    (geom : ∀ t : UnitParam,
      let x := D.solvedCurve t
      DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ g' (Ψ x) ∧
      (∀ᶠ z in 𝓝 x,g z=chartPullbackEdgeMetric (fderiv ℝ Ψ z) (g' (Ψ z))) ∧
      (∀ u v,g' (Ψ x) u v=g' (Ψ x) v u) ∧ Function.Injective (g' (Ψ x)) ∧
      Function.Surjective (fderiv ℝ Ψ x) ∧ MetricKoszulAt g D.Γ x ∧ MetricKoszulAt g' D'.Γ (Ψ x)) :
    geodesicChartConnectionLaw D D' Ψ := by
  intro t
  obtain ⟨hg,hg',hf,hS,hND,hJ,K,K'⟩ := geom t
  exact actual_koszul_geodesic_chart_law g g' D.Γ D'.Γ Ψ _ hΨ.contDiffAt hg hg'
    hf hS hND hJ K K' (D.solvedVelocity t) (D.solvedVelocity t)

variable [CompleteSpace Y]

/-- Actual signed length recomputed independently after a change of
chart from one and the same metric's Koszul relation and the checked
contraction-size conditions. No connection law is supplied as an input. -/
theorem actual_edge_moved_chart_same_energy (D : EdgeTube X) (D' : EdgeTube Y)
    (g : X→EdgeMetric X) (g' : Y→EdgeMetric Y) (Ψ : X→Y) (hΨ : ContDiff ℝ 2 Ψ)
    (h0 : Ψ D.start=D'.start) (h1 : Ψ (D.start+D.e)=D'.start+D'.e)
    (geom : ∀ t : UnitParam,
      let x := D.solvedCurve t
      DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ g' (Ψ x) ∧
      (∀ᶠ z in 𝓝 x,g z=chartPullbackEdgeMetric (fderiv ℝ Ψ z) (g' (Ψ z))) ∧
      (∀ u v,g' (Ψ x) u v=g' (Ψ x) v u) ∧ Function.Injective (g' (Ψ x)) ∧
      Function.Surjective (fderiv ℝ Ψ x) ∧ MetricKoszulAt g D.Γ x ∧ MetricKoszulAt g' D'.Γ (Ψ x))
    (L B : ℝ) (hL : 0≤L) (hB : 0≤B)
    (hOp : ∀ x∈Metric.closedBall D.start (D.a+D.r),‖fderiv ℝ Ψ x‖≤L)
    (hLipschitz : ∀ x∈Metric.closedBall D.start (D.a+D.r),
      ‖fderiv ℝ Ψ x-fderiv ℝ Ψ D.start‖≤B*‖x-D.start‖)
    (hr : L*D.r+B*(D.a+D.r)*D.a+B*D.a^2≤D'.r) :
    edgeEnergy g' D'.solvedCurve D'.solvedVelocity=edgeEnergy g D.solvedCurve D.solvedVelocity := by
  apply D.recomputed_chart_energy_eq_of_size D' Ψ hΨ h0 h1
    (actual_edge_koszul_connection_covariance D D' g g' Ψ hΨ geom)
    L B hL hB hOp hLipschitz hr g g'
  intro t
  exact (geom t).2.2.1.self_of_nhds

#print axioms actual_metric_pullback_direction
#print axioms actual_koszul_geodesic_chart_law
#print axioms actual_edge_koszul_connection_covariance
#print axioms actual_edge_moved_chart_same_energy
end
end SAQG.Sections.Gravity.ReggeInterpolation
