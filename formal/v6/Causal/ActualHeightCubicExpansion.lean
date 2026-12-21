import Causal.SourceHeightCubicExpansion
import Causal.ActualAllHeightRefinement

/-! TeX §12, lines 3741–3744, evaluated on the genuine Schur interval
read from the independently verified eleven-length action Hessian. -/
namespace SAQG.Causal.FacetTransport
open SAQG.Sixth.CutGluing
noncomputable section

theorem actual_measured_short_step_cubic_coefficient_and_quartic
    (c : ℝ) (hc : 0<c) :
    let C := actualRefinementClockCoeff c hc
    let E := (sourceReferenceEquatorRat:ℝ)
    let Z := (sourceReferencePolesRat:ℝ)
    ∃ M : ℝ, 0≤M ∧ ∀ {p y : ℝ}, 1≤p → p<y → y≤3 →
      ∀ (anchor : RegisteredOpenHinge→ℝ) (b : Bool),
      |refinedInterval C heightMetricA E Z p y -
        (-(1:ℝ)/(p*y*actualHeightSchurRead p y c anchor b)) -
        (C*heightMetricA^2*(Z+heightMetricA*p^2)/(E+heightMetricA*p^2)^4)*(y-p)^3|
      ≤ M*(y-p)^4 := by
  dsimp only
  obtain ⟨M,M0,H⟩ := actual_source_height_cubic_coefficient_and_quartic
    (C:=actualRefinementClockCoeff c hc) (Z:=(sourceReferencePolesRat:ℝ))
    height_metric_a_pos (sourceReferenceStep c hc).equator_pos
  refine ⟨M,M0,?_⟩
  intro p y P W Y a b
  rw [actual_real_height_interval_from_measured_rows
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) P) W (actual_all_height_exterior_branch P W Y) c a hc b]
  exact H P W.le Y

#print axioms actual_measured_short_step_cubic_coefficient_and_quartic
end
end SAQG.Causal.FacetTransport
