import Gravity.MaterialCKSpatialForcing
import Gravity.MaterialCKAnalyticLowerTensors

/-! Joint analyticity of the actual row table and earlier-stage forcing as
functions of genuine lower jets. Analyticity of an abstract matrix/RHS
is not assumed here. Nonzero measured determinant and actual analytic
chart/readings are the independent premises. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 1200
open Matrix Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialGramProjection
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.CompactReference
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

/-- Pointwise data for the prescribed source metric derivatives and
register forcing, not time evolution or the completed matrix. -/
structure AnalyticSpatialForcingAt (g : X→SpatialStageForcing) (x : X) : Prop where
  gss : AnalyticAt ℝ (fun a=>(g a).ds_gss) x
  a : ∀ i, AnalyticAt ℝ (fun a=>(g a).a i) x
  da : ∀ i k, AnalyticAt ℝ (fun a=>(g a).da i k) x
  dss : ∀ i k, AnalyticAt ℝ (fun a=>(g a).dss_g i k) x
  p : AnalyticAt ℝ (fun a=>(g a).pRow) x
  py : AnalyticAt ℝ (fun a=>(g a).pRowY) x

private theorem analytic_const_clm_apply (u : MovingInput) {f : X→MovingInput→L[ℝ]ℝ}
    (h : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun a=>f a u) x :=
  ((ContinuousLinearMap.apply ℝ ℝ u).analyticAt _).comp h

theorem original_CK_actual_common_rows_joint_analytic (p : ChartParameters)
    {j : X→LowerCKJet} {N : X→Tangent}
    (hj : AnalyticCKJetAt j x) (hN : AnalyticTangent N x)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (j x).point)
    (hM : AnalyticAt ℝ (movingActualMark p) ((j x).point,(j x).spatialRate 2)) :
    AnalyticRows (fun q=>analyticCKMatrix p (j q) (N q)) x := by
  intro i k
  let w := offsetBasis k
  let V := fun a=>actualChartVelocity p (j a).point w
  have hV : AnalyticTangent V x := targetVelocity_of_analytic_jet hF hj.point analyticAt_const
  have hP : AnalyticAt ℝ
      (fun a=>covectorP (movingActualMark p) ((j a).point,(j a).spatialRate 2) w) x :=
    analytic_const_clm_apply w (analytic_angular_P (j:=fun a=>(j a).angular) hM hj.point (hj.space 2))
  have hQ : AnalyticAt ℝ (fun a=>localJetQ (movingActualMark p) (j a).angular w) x :=
    analytic_const_clm_apply w
      (analytic_lower_angular_Q (j:=fun a=>(j a).angular) hM hj.point (hj.space 2) (hj.space2 2 2))
  induction i using Fin.addCases (m:=10) (n:=3) with
  | left i =>
    induction i using Fin.addCases (m:=4) (n:=6) with
    | left i =>
      cases i using Fin.cases with
      | zero =>
        simp only [analyticCKMatrix,Matrix.of_apply,Fin.addCases_left,lowerGramLeft,Fin.cases_zero]
        exact targetPair_analytic p.κ hV (targetVelocity_of_analytic_jet hF hj.point hj.sRate)
      | succ l =>
        simp only [analyticCKMatrix,Matrix.of_apply,Fin.addCases_left,lowerGramLeft,Fin.cases_succ]
        exact targetPair_analytic p.κ hV (targetVelocity_of_analytic_jet hF hj.point (hj.space l))
    | right l =>
      simp only [analyticCKMatrix,Matrix.of_apply,Fin.addCases_left,lowerGramLeft,Fin.addCases_right]
      exact analyticAt_const.mul (targetPair_analytic p.κ hV
        (actual_spatial_lower_analytic p hj (threeSpatialPairs l).1 (threeSpatialPairs l).2 hF))
  | right l =>
    fin_cases l
    · exact hP
    · exact hQ
    · exact targetPair_analytic p.κ hV hN

private theorem spatial_gram_analytic (p : ChartParameters) {j : X→LowerCKJet}
    {g : X→SpatialStageForcing} (hj : AnalyticCKJetAt j x) (hg : AnalyticSpatialForcingAt g x)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (j x).point)
    (s i l : Fin 3) :
    AnalyticAt ℝ (fun a=>spatialStageGramForcing p (j a) (g a) s i l) x := by
  have ht (k : Fin 3) : AnalyticTangent (fun a=>actualChartVelocity p (j a).point ((j a).spatialRate k)) x :=
    targetVelocity_of_analytic_jet hF hj.point (hj.space k)
  have htwo : AnalyticAt ℝ (fun _ : X=>(2:ℝ)) x := analyticAt_const
  have hs := htwo.mul (targetPair_analytic p.κ (actual_spatial_lower_analytic p hj s i hF)
    (actual_spatial_lower_analytic p hj s l hF))
  have hc := htwo.mul (targetPair_analytic p.κ (targetCurvature_analytic (ht s) (ht i) (ht s)) (ht l))
  exact (((hg.da i l).add (hg.da l i)).sub (hg.dss i l)).add hs |>.add hc

private theorem spatial_mark_analytic (p : ChartParameters) {j : X→LowerCKJet}
    {g : X→SpatialStageForcing} (hj : AnalyticCKJetAt j x) (hg : AnalyticSpatialForcingAt g x)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (j x).point)
    (hM : AnalyticAt ℝ (movingActualMark p) ((j x).point,(j x).spatialRate 2))
    (hD : (offsetDecodedMatrix p (j x).point).det≠0) (s : Fin 3) :
    AnalyticAt ℝ (fun a=>spatialStageMarkForcing p (j a) (g a) s) x := by
  have hΓ := analytic_decodedConnectionCorrection p (j x).point ((j x).spatialRate s) hF hD
  have ha := analytic_lower_angular_remainder (j:=fun a=>spatialStageMarkJet (j a) s)
    hM hΓ hj.point (hj.space 2) (hj.space s) (hj.space2 2 s)
  exact hg.py.neg.sub ha

/-- The genuine earlier z and x covariant solves and ordinary decoded
connection are analytic jointly in actual lower jets and free readings. -/
theorem original_CK_actual_spatial_solved_joint_analytic (p : ChartParameters)
    {j : X→LowerCKJet} {N : X→Tangent} {g : X→SpatialStageForcing}
    {cZ : X→Fin 8→ℝ} {cX : X→Fin 5→ℝ}
    (hj : AnalyticCKJetAt j x) (hN : AnalyticTangent N x) (hg : AnalyticSpatialForcingAt g x)
    (hcz : ∀ i, AnalyticAt ℝ (fun a=>cZ a i) x) (hcx : ∀ i, AnalyticAt ℝ (fun a=>cX a i) x)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (j x).point)
    (hM : AnalyticAt ℝ (movingActualMark p) ((j x).point,(j x).spatialRate 2))
    (hD : (offsetDecodedMatrix p (j x).point).det≠0)
    (hR : (analyticCKMatrix p (j x) (N x)).det≠0) :
    AnalyticAt ℝ (fun a=>spatialStageOrdinaryAcceleration p (j a) 0
      (zStageCovariantCoordinates p (j a) (g a) (N a) (cZ a))) x ∧
    AnalyticAt ℝ (fun a=>spatialStageOrdinaryAcceleration p (j a) 1
      (xStageCovariantCoordinates p (j a) (g a) (N a) (cX a))) x := by
  have hr := original_CK_actual_common_rows_joint_analytic p hj hN hF hM
  have hdr := original_spatial_stage_completions_nonsingular p (j x) (N x) hR
  have hZA : AnalyticRows (fun a=>originalZCompleted p (j a) (N a)) x :=
    fun i k=>hr (originalZRowOrder i) k
  have hXA : AnalyticRows (fun a=>originalXCompleted p (j a) (N a)) x :=
    fun i k=>hr (originalXRowOrder i) k
  have hzR (i : Fin 5) : AnalyticAt ℝ (fun a=>originalZStageRhs p (j a) (g a) i) x := by
    fin_cases i
    · exact hg.gss.div_const (c:=2)
    · exact hg.a 2
    · exact spatial_gram_analytic p hj hg hF 0 2 2
    · exact hg.p
    · exact spatial_mark_analytic p hj hg hF hM hD 0
  have hxR (i : Fin 8) : AnalyticAt ℝ (fun a=>originalXStageRhs p (j a) (g a) i) x := by
    fin_cases i
    · exact hg.gss.div_const (c:=2)
    · exact hg.a 0
    · exact hg.a 2
    · exact spatial_gram_analytic p hj hg hF 1 0 0
    · exact spatial_gram_analytic p hj hg hF 1 0 2
    · exact spatial_gram_analytic p hj hg hF 1 2 2
    · exact hg.p
    · exact spatial_mark_analytic p hj hg hF hM hD 1
  have hzr (i : Fin 13) : AnalyticAt ℝ
      (fun a : X=>show ℝ from Fin.addCases (m:=5) (n:=8) (originalZStageRhs p (j a) (g a)) (cZ a) i) x := by
    fin_cases i
    · exact hzR 0
    · exact hzR 1
    · exact hzR 2
    · exact hzR 3
    · exact hzR 4
    · exact hcz 0
    · exact hcz 1
    · exact hcz 2
    · exact hcz 3
    · exact hcz 4
    · exact hcz 5
    · exact hcz 6
    · exact hcz 7
  have hxr (i : Fin 13) : AnalyticAt ℝ
      (fun a : X=>show ℝ from Fin.addCases (m:=8) (n:=5) (originalXStageRhs p (j a) (g a)) (cX a) i) x := by
    fin_cases i
    · exact hxR 0
    · exact hxR 1
    · exact hxR 2
    · exact hxR 3
    · exact hxR 4
    · exact hxR 5
    · exact hxR 6
    · exact hxR 7
    · exact hcx 0
    · exact hcx 1
    · exact hcx 2
    · exact hcx 3
    · exact hcx 4
  have haz : AnalyticAt ℝ (fun a=>zStageCovariantCoordinates p (j a) (g a) (N a) (cZ a)) x :=
    finite_analytic_mulvec_solve hZA hdr.1 hzr
  have hax : AnalyticAt ℝ (fun a=>xStageCovariantCoordinates p (j a) (g a) (N a) (cX a)) x :=
    finite_analytic_mulvec_solve hXA hdr.2 hxr
  have hgΓ (s : Fin 3) : AnalyticAt ℝ
      (fun a=>decodedConnectionCorrection p (j a).point ((j a).spatialRate s)) x :=
    AnalyticAt.comp (f:=fun a : X=>((j a).point,(j a).spatialRate s))
      (analytic_decodedConnectionCorrection p (j x).point ((j x).spatialRate s) hF hD)
      (hj.point.prod (hj.space s))
  have hzero : AnalyticAt ℝ (fun _ : X=>(0:Spacetime)) x := analyticAt_const
  exact ⟨(hzero.prod haz).sub (hgΓ 0),(hzero.prod hax).sub (hgΓ 1)⟩

#print axioms original_CK_actual_common_rows_joint_analytic
#print axioms original_CK_actual_spatial_solved_joint_analytic
end SAQG.Sections.Gravity.MaterialGramConnection
