import Gravity.ReggeChartGeodesicCovariance

/-! Sufficient quantitative chart control for inclusion in the
destination contraction tube of the verified short-geodesic chart
energy comparison. This estimate is separate from the exact
chain rule and uniqueness identity. -/
namespace SAQG.Sections.Gravity.GeodesicBVP
open Set ReggeInterpolation
open scoped ContDiff Interval
noncomputable section
set_option maxHeartbeats 950000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A moved velocity differs from the new straight chord by a bound
of order a² when the source tube has r=O(a²). The norm of the moved
curve itself, and the source speed deviation, are both deduced from
the actual fixed point. -/
theorem EdgeTube.transformed_velocity_ball_bound (D : EdgeTube X) (Ψ : X→Y)
    (hΨ : ContDiff ℝ 1 Ψ) (L B : ℝ) (hL : 0≤L) (hB : 0≤B)
    (hOp : ∀ x∈Metric.closedBall D.start (D.a+D.r),‖fderiv ℝ Ψ x‖≤L)
    (hLipschitz : ∀ x∈Metric.closedBall D.start (D.a+D.r),
      ‖fderiv ℝ Ψ x-fderiv ℝ Ψ D.start‖≤B*‖x-D.start‖)
    (t : UnitParam) :
    ‖D.chartVelocity Ψ t-(Ψ (D.start+D.e)-Ψ D.start)‖≤L*D.r+B*(D.a+D.r)*D.a+B*D.a^2 := by
  let x := D.solvedCurve t
  let J := fderiv ℝ Ψ x
  let J₀ := fderiv ℝ Ψ D.start
  have hxEq : x=D.pos D.fixed t := by
    change straight D.start D.e t+D.deviation t=_
    rw [D.pos_eq_fixed]
    rfl
  have hx : ‖x-D.start‖≤D.a+D.r := by
    rw [hxEq]
    exact D.pos_bound _ ((D.ball_iff _).mp D.fixed.property) t
  have hxK : x∈Metric.closedBall D.start (D.a+D.r) := mem_closedBall_iff_norm.mpr hx
  have h₁ : ‖J (D.deviationVel t)‖≤L*D.r :=
    (J.le_opNorm _).trans (mul_le_mul (hOp x hxK) (D.solves.speed t) (norm_nonneg _) hL)
  have hJ : ‖J-J₀‖≤B*(D.a+D.r) :=
    (hLipschitz x hxK).trans (mul_le_mul_of_nonneg_left hx hB)
  have h₂ : ‖(J-J₀) D.e‖≤B*(D.a+D.r)*D.a :=
    ((J-J₀).le_opNorm _).trans (mul_le_mul hJ D.edge_bound (norm_nonneg _) (by
      exact mul_nonneg hB (add_nonneg D.a_nonneg D.r_nonneg)))
  let K := Metric.closedBall D.start D.a
  have hK : Convex ℝ K := convex_closedBall _ _
  have h0 : D.start∈K := Metric.mem_closedBall_self D.a_nonneg
  have hEnd : D.start+D.e∈K := by
    apply mem_closedBall_iff_norm.mpr
    rw [add_sub_cancel_left]
    exact D.edge_bound
  have hBound (y : X) (hy : y∈K) : ‖fderiv ℝ Ψ y-J₀‖≤B*D.a := by
    have hY := mem_closedBall_iff_norm.mp hy
    have hY' := mem_closedBall_iff_norm.mpr (hY.trans (le_add_of_nonneg_right D.r_nonneg))
    exact (hLipschitz y hY').trans (mul_le_mul_of_nonneg_left hY hB)
  have h₃ : ‖(Ψ (D.start+D.e)-Ψ D.start)-J₀ D.e‖≤B*D.a^2 := by
    have h := hK.norm_image_sub_le_of_norm_fderiv_le'
      (fun y _ => hΨ.differentiable (by norm_num) y) hBound h0 hEnd
    rw [add_sub_cancel_left] at h
    exact h.trans ((mul_le_mul_of_nonneg_left D.edge_bound (mul_nonneg hB D.a_nonneg)).trans_eq (by ring))
  have hdec : D.chartVelocity Ψ t-(Ψ (D.start+D.e)-Ψ D.start)=
      J (D.deviationVel t)+(J-J₀) D.e+ -((Ψ (D.start+D.e)-Ψ D.start)-J₀ D.e) := by
    change J (D.e+D.deviationVel t)-_ = _
    rw [map_add,show (J-J₀) D.e=J D.e-J₀ D.e from rfl]
    abel
  rw [hdec]
  calc
    _≤(‖J (D.deviationVel t)‖+‖(J-J₀) D.e‖)+‖-((Ψ (D.start+D.e)-Ψ D.start)-J₀ D.e)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _≤_ := by rw [norm_neg]; exact add_le_add (add_le_add h₁ h₂) h₃

theorem EdgeTube.recomputed_chart_energy_eq_of_size
    (D : EdgeTube X) (D' : EdgeTube Y) (Ψ : X→Y)
    (hΨ : ContDiff ℝ 2 Ψ) (h0 : Ψ D.start=D'.start) (h1 : Ψ (D.start+D.e)=D'.start+D'.e)
    (hConnection : geodesicChartConnectionLaw D D' Ψ)
    (L B : ℝ) (hL : 0≤L) (hB : 0≤B)
    (hOp : ∀ x∈Metric.closedBall D.start (D.a+D.r),‖fderiv ℝ Ψ x‖≤L)
    (hLipschitz : ∀ x∈Metric.closedBall D.start (D.a+D.r),
      ‖fderiv ℝ Ψ x-fderiv ℝ Ψ D.start‖≤B*‖x-D.start‖)
    (hr : L*D.r+B*(D.a+D.r)*D.a+B*D.a^2≤D'.r)
    (g : X→EdgeMetric X) (g' : Y→EdgeMetric Y)
    (hMetric : ∀ t : UnitParam,g (D.solvedCurve t)=
      chartPullbackEdgeMetric (fderiv ℝ Ψ (D.solvedCurve t)) (g' (Ψ (D.solvedCurve t)))) :
    edgeEnergy g' D'.solvedCurve D'.solvedVelocity=edgeEnergy g D.solvedCurve D.solvedVelocity := by
  have he : D'.e=Ψ (D.start+D.e)-Ψ D.start := by rw [h1,h0]; abel
  apply D.recomputed_chart_energy_eq D' Ψ hΨ h0 h1 hConnection _ g g' hMetric
  intro t
  rw [he]
  exact (D.transformed_velocity_ball_bound Ψ (hΨ.of_le (by norm_num)) L B hL hB hOp hLipschitz t).trans hr

#print axioms EdgeTube.transformed_velocity_ball_bound
#print axioms EdgeTube.recomputed_chart_energy_eq_of_size
end
end SAQG.Sections.Gravity.GeodesicBVP
