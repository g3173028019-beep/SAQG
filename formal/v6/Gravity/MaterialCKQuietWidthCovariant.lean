import Gravity.MaterialCKQuietArcDrive

/-! On the literal positive-width circular chart, the varying width
normal has derivative exactly (dλ) times the arc tangent. This binds
the spatial width derivative of a normal launch to real target
geometry, rather than a separately prescribed row coefficient. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Sections.Gravity.QuietAnalyticChart
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1400000

def actualCircularArcPhase (p : ChartParameters) (q : MovingInput) : ℝ :=
  arcSource p q+q.2 1

def actualCircularWidthNormal (p : ChartParameters) (q : MovingInput) : Tangent :=
  (![0,Real.cos (actualCircularArcPhase p q),Real.sin (actualCircularArcPhase p q),0,0],0)

def actualCircularArcTangent (p : ChartParameters) (q : MovingInput) : Tangent :=
  (![0,-Real.sin (actualCircularArcPhase p q),Real.cos (actualCircularArcPhase p q),0,0],0)

theorem actual_circular_width_normal_analytic
    (p : ChartParameters) (q : MovingInput) (ha : AnalyticAt ℝ (actualCircularArcPhase p) q) :
    AnalyticTangent (actualCircularWidthNormal p) q := by
  refine ⟨?_,analyticAt_const⟩
  intro i
  fin_cases i
  · exact analyticAt_const
  · exact Real.analyticAt_cos.comp ha
  · exact Real.analyticAt_sin.comp ha
  · exact analyticAt_const
  · exact analyticAt_const

theorem actual_circular_width_covariant_derivative
    (p : ChartParameters) (U Ui : MovingInput→M3) (q d : MovingInput)
    (ha : AnalyticAt ℝ (actualCircularArcPhase p) q) :
    covariant U Ui (actualCircularWidthNormal p) d q =
      scalarPartial (actualCircularArcPhase p) d q • actualCircularArcTangent p q := by
  have hd := ha.differentiableAt.hasFDerivAt
  have hc := hd.cos.fderiv
  have hs := hd.sin.fderiv
  apply Prod.ext
  · funext i
    fin_cases i
    · change fderiv ℝ (fun _ : MovingInput=>0) q d = scalarPartial (actualCircularArcPhase p) d q*(0:ℝ)
      simp
    · change fderiv ℝ (fun x=>Real.cos (actualCircularArcPhase p x)) q d =
        scalarPartial (actualCircularArcPhase p) d q * (-Real.sin (actualCircularArcPhase p q))
      rw [hc]
      exact mul_comm _ _
    · change fderiv ℝ (fun x=>Real.sin (actualCircularArcPhase p x)) q d =
        scalarPartial (actualCircularArcPhase p) d q * Real.cos (actualCircularArcPhase p q)
      rw [hs]
      exact mul_comm _ _
    · change fderiv ℝ (fun _ : MovingInput=>0) q d = scalarPartial (actualCircularArcPhase p) d q*(0:ℝ)
      simp
    · change fderiv ℝ (fun _ : MovingInput=>0) q d = scalarPartial (actualCircularArcPhase p) d q*(0:ℝ)
      simp
  · change compactCovRate (lieRate U Ui d q) 0 (fderiv ℝ (fun _ : MovingInput=>(0:M3)) q d) =
      scalarPartial (actualCircularArcPhase p) d q • (0:M3)
    simp [compactCovRate,bracket]

theorem original_actual_launch_spatial_width_projection
    (p : ChartParameters) (U Ui : MovingInput→M3) (Y : MovingInput→Tangent)
    (q d : MovingInput)
    (ha : AnalyticAt ℝ (actualCircularArcPhase p) q) (hY : AnalyticTangent Y q)
    (orth : (fun x=>targetPair p.κ (Y x) (actualCircularWidthNormal p x)) =ᶠ[𝓝 q] 0) :
    targetPair p.κ (covariant U Ui Y d q) (actualCircularWidthNormal p q) =
      -(scalarPartial (actualCircularArcPhase p) d q*targetPair p.κ (Y q) (actualCircularArcTangent p q)) := by
  have H := target_pair_partial p.κ (U:=U) (C:=Ui) hY
    (actual_circular_width_normal_analytic p q ha) d
  have E : scalarPartial (fun x=>targetPair p.κ (Y x) (actualCircularWidthNormal p x)) d q = 0 := by
    unfold scalarPartial
    rw [orth.fderiv_eq]
    simp
  rw [E,actual_circular_width_covariant_derivative p U Ui q d ha] at H
  let L := targetLowering p.κ (Y q)
  have K : targetPair p.κ (Y q) (scalarPartial (actualCircularArcPhase p) d q • actualCircularArcTangent p q) =
      scalarPartial (actualCircularArcPhase p) d q*targetPair p.κ (Y q) (actualCircularArcTangent p q) := by
    rw [targetPair_symm]
    change L (scalarPartial (actualCircularArcPhase p) d q • actualCircularArcTangent p q)=_
    rw [map_smul]
    change scalarPartial (actualCircularArcPhase p) d q*targetPair p.κ (actualCircularArcTangent p q) (Y q)=_
    rw [targetPair_symm]
  rw [K] at H
  linarith only [H]

#print axioms actual_circular_width_covariant_derivative
#print axioms original_actual_launch_spatial_width_projection
end
end SAQG.Sections.Gravity.MaterialGramConnection
