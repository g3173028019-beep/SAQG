import Dynamics.PressureEdge
import Release.Threshold

/-! The two genuinely different leading powers in the held comparison
(§25). The orientation is the clamped first-window form, not the
released inverse measure. Its measured representative must be identified
on the actual window before using this result for a load preparation. -/
noncomputable section
open Filter Set Topology MeasureTheory
open SAQG.Release.Threshold
namespace SAQG.Full.Dynamics.PressureLineMoments

theorem shared_threshold_relative_pressure_phase (R : ℝ → ℝ) (y a b M : ℝ)
    (hy : 0<y) (ha : 0<a) (hb : 0<b)
    (hR : Measurable R) (h₀ : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 1)) :
    Tendsto (fun δ => firstWindowCut R (4*y) M δ /
      (δ*shiftedPressureCut y a b (4*y+δ))) (𝓝[>] 0) (𝓝 (M/(12*Real.pi))) := by
  have H := (loaded_cut_edge_limit R (4*y) M hR h₀).div
    (shifted_pressure_actual_root_opening y a b hy ha hb)
    (by positivity : y/(2*Real.sqrt (4*y))≠0)
  have hQ : (M*Real.sqrt (4*y)/(96*Real.pi))/(y/(2*Real.sqrt (4*y))) =
        M/(12*Real.pi) := by
    have hY : 0<4*y := by positivity
    have hs : 0<Real.sqrt (4*y) := Real.sqrt_pos.2 hY
    field_simp [hy.ne',Real.pi_ne_zero,hs.ne']
    nlinarith [congrArg (fun t : ℝ => M*t) (Real.sq_sqrt hY.le)]
  rw [hQ] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with δ hδ
  have hd : 0<δ := hδ
  have hs : 0<Real.sqrt δ := Real.sqrt_pos.2 hd
  let P := shiftedPressureCut y a b (4*y+δ)
  let C := firstWindowCut R (4*y) M δ
  change C/(δ*Real.sqrt δ)/(P/Real.sqrt δ)=C/(δ*P)
  by_cases hP : P=0
  · simp [hP]
  field_simp [hP,hs.ne',hd.ne']

#print axioms shared_threshold_relative_pressure_phase
end SAQG.Full.Dynamics.PressureLineMoments
