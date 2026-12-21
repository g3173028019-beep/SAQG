import Gravity.ReggeGeodesicChartEnergy
import Gravity.GeodesicBVP

/-! A short edge actually re-solved in a transformed chart. The
classical connection transformation and membership in the destination
contraction ball are explicit. Neither equality of independently
computed trajectories nor their signed length is a hypothesis. -/
namespace SAQG.Sections.Gravity.GeodesicBVP
open Set ReggeInterpolation
open scoped ContDiff Interval
noncomputable section
set_option maxHeartbeats 1100000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

def EdgeTube.solvedCurve (D : EdgeTube X) (t : ℝ) : X :=
  straight D.start D.e t+D.deviation t

def EdgeTube.solvedVelocity (D : EdgeTube X) (t : ℝ) : X :=
  D.e+D.deviationVel t

theorem EdgeTube.solvedCurve_deriv (D : EdgeTube X) (t : UnitParam) :
    HasDerivAt D.solvedCurve (D.solvedVelocity t) t :=
  (straight_deriv _ _ _).add (D.solves.deriv t)

theorem EdgeTube.solvedVelocity_deriv (D : EdgeTube X) (t : UnitParam) :
    HasDerivAt D.solvedVelocity (-(D.Γ (D.solvedCurve t)) (D.solvedVelocity t) (D.solvedVelocity t)) t :=
  (D.solves.acceleration t).const_add D.e

theorem EdgeTube.solvedCurve_ends (D : EdgeTube X) :
    D.solvedCurve 0=D.start ∧ D.solvedCurve 1=D.start+D.e := by
  simp [EdgeTube.solvedCurve,straight,D.solves.ends.1,D.solves.ends.2]

def EdgeTube.chartVelocity (D : EdgeTube X) (Ψ : X→Y) (t : ℝ) : Y :=
  (fderiv ℝ Ψ (D.solvedCurve t)) (D.solvedVelocity t)

def geodesicChartConnectionLaw (D : EdgeTube X) (D' : EdgeTube Y) (Ψ : X→Y) : Prop :=
  ∀ t : UnitParam,
    let x := D.solvedCurve t
    let v := D.solvedVelocity t
    let J := fderiv ℝ Ψ x
    J (D.Γ x v v)=(fderiv ℝ (fderiv ℝ Ψ) x v) v+D'.Γ (Ψ x) (J v) (J v)

theorem EdgeTube.transformed_curves_solve (D : EdgeTube X) (D' : EdgeTube Y) (Ψ : X→Y)
    (hΨ : ContDiff ℝ 2 Ψ) (h0 : Ψ D.start=D'.start)
    (h1 : Ψ (D.start+D.e)=D'.start+D'.e)
    (hConnection : geodesicChartConnectionLaw D D' Ψ)
    (hTube : ∀ t : UnitParam,‖D.chartVelocity Ψ t-D'.e‖≤D'.r) :
    D'.Solves (fun t => Ψ (D.solvedCurve t)-straight D'.start D'.e t)
      (fun t => D.chartVelocity Ψ t-D'.e) := by
  have hγ : Continuous D.solvedCurve :=
    ((continuous_const.add (continuous_id.smul continuous_const)).add D.solves.cont_pos)
  have hv : Continuous D.solvedVelocity := continuous_const.add D.solves.cont_vel
  have hD : ContDiff ℝ 1 (fderiv ℝ Ψ) := hΨ.fderiv_right (by norm_num)
  have hV : Continuous (D.chartVelocity Ψ) := (hD.continuous.comp hγ).clm_apply hv
  refine ⟨(hΨ.continuous.comp hγ).sub (continuous_const.add (continuous_id.smul continuous_const)),
    hV.sub continuous_const,?_,?_,?_,hTube⟩
  · simp [D.solvedCurve_ends.1,D.solvedCurve_ends.2,h0,h1,straight]
  · intro t
    exact ((hΨ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt _ (D.solvedCurve_deriv t)).sub
      (straight_deriv D'.start D'.e t)
  · intro t
    let x := D.solvedCurve t
    let v := D.solvedVelocity t
    let J := fderiv ℝ Ψ x
    have hF := ((hD.differentiable (by norm_num) x).hasFDerivAt.comp_hasDerivAt _
      (D.solvedCurve_deriv t)).clm_apply (D.solvedVelocity_deriv t)
    have hF' := hF.sub_const D'.e
    have he : (fderiv ℝ (fderiv ℝ Ψ) x v) v+J (-(D.Γ x v v)) =
        -(D'.Γ (Ψ x) (J v) (J v)) := by
      rw [map_neg,show J (D.Γ x v v)=(fderiv ℝ (fderiv ℝ Ψ) x v) v+
        D'.Γ (Ψ x) (J v) (J v) from hConnection t]
      abel
    change HasDerivAt (fun s => D.chartVelocity Ψ s-D'.e)
      (-(D'.Γ (straight D'.start D'.e t+(Ψ x-straight D'.start D'.e t)))
        (D'.e+(J v-D'.e)) (D'.e+(J v-D'.e))) t
    rw [show straight D'.start D'.e t+(Ψ x-straight D'.start D'.e t)=Ψ x by abel,
      show D'.e+(J v-D'.e)=J v by abel,←he]
    exact hF'

theorem EdgeTube.recomputed_chart_curve_velocity_eq (D : EdgeTube X) (D' : EdgeTube Y) (Ψ : X→Y)
    (hΨ : ContDiff ℝ 2 Ψ) (h0 : Ψ D.start=D'.start)
    (h1 : Ψ (D.start+D.e)=D'.start+D'.e)
    (hConnection : geodesicChartConnectionLaw D D' Ψ)
    (hTube : ∀ t : UnitParam,‖D.chartVelocity Ψ t-D'.e‖≤D'.r) (t : UnitParam) :
    Ψ (D.solvedCurve t)=D'.solvedCurve t ∧ D.chartVelocity Ψ t=D'.solvedVelocity t := by
  have h := D'.unique (D.transformed_curves_solve D' Ψ hΨ h0 h1 hConnection hTube) t
  change Ψ (D.solvedCurve t)-straight D'.start D'.e t=D'.deviation t ∧
    D.chartVelocity Ψ t-D'.e=D'.deviationVel t at h
  unfold EdgeTube.solvedCurve EdgeTube.solvedVelocity
  exact ⟨by rw [←h.1]; abel,by rw [←h.2]; abel⟩

theorem EdgeTube.recomputed_chart_energy_eq
    (D : EdgeTube X) (D' : EdgeTube Y) (Ψ : X→Y)
    (hΨ : ContDiff ℝ 2 Ψ) (h0 : Ψ D.start=D'.start)
    (h1 : Ψ (D.start+D.e)=D'.start+D'.e)
    (hConnection : geodesicChartConnectionLaw D D' Ψ)
    (hTube : ∀ t : UnitParam,‖D.chartVelocity Ψ t-D'.e‖≤D'.r)
    (g : X→EdgeMetric X) (g' : Y→EdgeMetric Y)
    (hMetric : ∀ t : UnitParam,g (D.solvedCurve t)=
      chartPullbackEdgeMetric (fderiv ℝ Ψ (D.solvedCurve t)) (g' (Ψ (D.solvedCurve t)))) :
    edgeEnergy g' D'.solvedCurve D'.solvedVelocity=edgeEnergy g D.solvedCurve D.solvedVelocity := by
  have h := actual_path_edgeEnergy_chart_eq Ψ g g' D.solvedCurve D.solvedVelocity
    (fun t ht => hMetric ⟨t,by simpa [uIcc_of_le (zero_le_one : (0:ℝ)≤1)] using ht⟩)
  rw [←h]
  unfold edgeEnergy
  apply intervalIntegral.integral_congr
  intro t ht
  let u : UnitParam := ⟨t,by simpa [uIcc_of_le (zero_le_one : (0:ℝ)≤1)] using ht⟩
  have H := D.recomputed_chart_curve_velocity_eq D' Ψ hΨ h0 h1 hConnection hTube u
  change g' (D'.solvedCurve t) (D'.solvedVelocity t) (D'.solvedVelocity t)=
    g' (Ψ (D.solvedCurve t)) (D.chartVelocity Ψ t) (D.chartVelocity Ψ t)
  rw [H.1,H.2]

#print axioms EdgeTube.transformed_curves_solve
#print axioms EdgeTube.recomputed_chart_curve_velocity_eq
#print axioms EdgeTube.recomputed_chart_energy_eq
end
end SAQG.Sections.Gravity.GeodesicBVP
