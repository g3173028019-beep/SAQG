
import Gravity.MaterialCKQuietZLaunchSolve
import Gravity.MaterialCKSpatialAnalytic

/-! Joint analytic dependence of the exact z launch on its entire
incoming measured jet and small mark data. The positivity of the
real branch is derived at the quiet control and hence near it. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Filter Set
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialInitialVelocity
open SAQG.Sections.Gravity.MaterialGramProjection
open SAQG.Sections.Gravity.QuietMaterialReference

attribute [local irreducible] analyticCKMatrix originalZCompleted targetPair
  movingLaboratory movingU movingInv
set_option backward.isDefEq.respectTransparency true
set_option linter.constructorNameAsVariable false

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

private theorem analytic_z_offset_direction {a : X→FieldOffsets} (h : AnalyticAt ℝ a x) :
    AnalyticAt ℝ (fun r=>offsetDirection (a r)) x :=
  (analyticAt_const : AnalyticAt ℝ (fun _ : X=>(0:Spacetime)) x).prod h

private theorem analytic_z_request {b q : X→ℝ} (hb : AnalyticAt ℝ b x) (hq : AnalyticAt ℝ q x)
    (i : Fin 13) : AnalyticAt ℝ (fun r=>zLaunchLinearRequest (b r) (q r) i) x := by
  fin_cases i <;> first | exact hb | exact hq | exact analyticAt_const

theorem original_Z_launch_analytic_near_quiet (p : ChartParameters)
    {j : X→LowerCKJet} {N : X→Tangent} {b q g : X→ℝ}
    (hj : AnalyticCKJetAt j x) (hN : AnalyticTangent N x)
    (hb : AnalyticAt ℝ b x) (hq : AnalyticAt ℝ q x) (hg : AnalyticAt ℝ g x)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (j x).point)
    (hM : AnalyticAt ℝ (movingActualMark p) ((j x).point,(j x).spatialRate 2))
    (hR : (analyticCKMatrix p (j x) (N x)).det≠0)
    (hb0 : b x=0) (hq0 : q x=0)
    (hg0 : g x=targetPair p.κ (actualChartVelocity p (j x).point ((j x).spatialRate 0))
      (actualChartVelocity p (j x).point ((j x).spatialRate 0))) :
    AnalyticAt ℝ (fun r=>originalZLaunchVelocity p (j r) (N r) (b r) (q r) (g r)) x ∧
    (∀ᶠ r in 𝓝 x,
      let u := originalZLaunchVelocity p (j r) (N r) (b r) (q r) (g r)
      targetPair p.κ (actualChartVelocity p (j r).point u) (actualChartVelocity p (j r).point u)=g r ∧
        zLaunchLinearRows p (j r) u=zLaunchLinearRows p (j r) ((j r).spatialRate 0)+
          ![0,0,b r,q r]) := by
  let A (r : X) := originalZCompleted p (j r) (N r)
  have aRows := original_CK_actual_common_rows_joint_analytic p hj hN hF hM
  have Arows : AnalyticRows A x := by
    intro i k
    unfold A originalZCompleted
    exact aRows (originalZRowOrder i) k
  have Aunit : (A x).det≠0 := (original_spatial_stage_completions_nonsingular _ _ _ hR).1
  let w (r : X) := zLaunchNormOffset p (j r) (N r)
  let v (r : X) := zLaunchLinearOffset p (j r) (N r) (b r) (q r)
  have hw : AnalyticAt ℝ w x :=
    finite_analytic_mulvec_solve (R:=fun _=>zLaunchNormRequest) Arows Aunit
      (fun _=>analyticAt_const)
  have hv : AnalyticAt ℝ v x := finite_analytic_mulvec_solve Arows Aunit (analytic_z_request hb hq)
  let u₀ (r : X) := (j r).spatialRate 0+offsetDirection (v r)
  let W (r : X) := actualChartVelocity p (j r).point (offsetDirection (w r))
  let V (r : X) := actualChartVelocity p (j r).point (u₀ r)
  have hu₀ : AnalyticAt ℝ u₀ x := (hj.space 0).add (analytic_z_offset_direction hv)
  have hW : AnalyticTangent W x := targetVelocity_of_analytic_jet hF hj.point (analytic_z_offset_direction hw)
  have hV : AnalyticTangent V x := targetVelocity_of_analytic_jet hF hj.point hu₀
  let c₂ (r : X) := targetPair p.κ (W r) (W r)
  let c₁ (r : X) := 2*targetPair p.κ (V r) (W r)
  let c₀ (r : X) := targetPair p.κ (V r) (V r)-g r
  have hc₂ : AnalyticAt ℝ c₂ x := targetPair_analytic p.κ hW hW
  have hc₁ : AnalyticAt ℝ c₁ x := analyticAt_const.mul (targetPair_analytic p.κ hV hW)
  have hc₀ : AnalyticAt ℝ c₀ x := (targetPair_analytic p.κ hV hV).sub hg
  have hlocal := original_z_launch_quiet_root_is_regular p (j x) (N x) hR
  have hp : c₁ x=2 := by
    change 2*targetPair p.κ (actualChartVelocity p (j x).point
      ((j x).spatialRate 0+offsetDirection (zLaunchLinearOffset p (j x) (N x) (b x) (q x))))
      (offsetTangentLinear p (j x).point (zLaunchNormOffset p (j x) (N x)))=2
    rw [hb0,hq0]
    exact hlocal.1
  have hd : velocityDisc (c₂ x) (c₁ x) (c₀ x)=4 := by
    change velocityDisc
      (targetPair p.κ (offsetTangentLinear p (j x).point (w x)) (offsetTangentLinear p (j x).point (w x)))
      (2*targetPair p.κ (actualChartVelocity p (j x).point
        ((j x).spatialRate 0+offsetDirection (zLaunchLinearOffset p (j x) (N x) (b x) (q x))))
        (offsetTangentLinear p (j x).point (w x)))
      (targetPair p.κ (actualChartVelocity p (j x).point
        ((j x).spatialRate 0+offsetDirection (zLaunchLinearOffset p (j x) (N x) (b x) (q x))))
        (actualChartVelocity p (j x).point
          ((j x).spatialRate 0+offsetDirection (zLaunchLinearOffset p (j x) (N x) (b x) (q x))))-g x)=4
    rw [hb0,hq0,hg0]
    exact hlocal.2.1
  have hp' : 0<c₁ x := hp.symm ▸ (by norm_num : (0:ℝ)<2)
  have hd' : 0<velocityDisc (c₂ x) (c₁ x) (c₀ x) := hd.symm ▸ (by norm_num : (0:ℝ)<4)
  have hcDisc : AnalyticAt ℝ (fun r=>velocityDisc (c₂ r) (c₁ r) (c₀ r)) x :=
    (hc₁.pow 2).sub ((analyticAt_const.mul hc₂).mul hc₀)
  refine ⟨hu₀.add ((original_velocity_quadratic_root_analytic hc₂ hc₁ hc₀ hp' hd').smul
    (analytic_z_offset_direction hw)),?_⟩
  have hRanks := aRows.det.continuousAt.eventually_ne hR
  have hPos := hc₁.continuousAt.eventually (Ioi_mem_nhds hp')
  have hDisc := hcDisc.continuousAt.eventually (Ioi_mem_nhds hd')
  filter_upwards [hRanks,hPos,hDisc] with r hr hPr hDr
  exact original_Z_launch_exact_metric_mark p (j r) (N r) hr (b r) (q r) (g r) hPr hDr

#print axioms original_Z_launch_analytic_near_quiet
end SAQG.Sections.Gravity.MaterialGramConnection
