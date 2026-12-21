import Gravity.MaterialCKSpatialAnalytic

/-! Actual solved temporal ordinary Cauchy equation is jointly analytic
in its legitimate lower source jets, metric/mark forcing data and
completion. Neither analyticity of the computed matrix/forcing nor
existence of any Cauchy solution is taken as a premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
open Matrix
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.CompactReference

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

theorem original_CK_actual_temporal_rhs_joint_analytic (p : ChartParameters)
    {j : X→LowerCKJet} {g : X→CKForcing}
    (hj : AnalyticCKJetAt j x) (hg : AnalyticCKForcingAt g x)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (j x).point)
    (hM : AnalyticAt ℝ (movingActualMark p) ((j x).point,(j x).spatialRate 2))
    (hD : (offsetDecodedMatrix p (j x).point).det≠0) (i : Fin 13) :
    AnalyticAt ℝ (fun a=>analyticCKRHS p (j a) (g a) i) x := by
  have hv : AnalyticTangent (fun a=>actualChartVelocity p (j a).point (j a).sRate) x :=
    targetVelocity_of_analytic_jet hF hj.point hj.sRate
  have hx (k : Fin 3) : AnalyticTangent
      (fun a=>actualChartVelocity p (j a).point ((j a).spatialRate k)) x :=
    targetVelocity_of_analytic_jet hF hj.point (hj.space k)
  have htwo : AnalyticAt ℝ (fun _ : X=>(2:ℝ)) x := analyticAt_const
  have hL : AnalyticAt ℝ (fun a=>localJetRemainder (movingActualMark p)
      (fun w : MovingInput×MovingInput=>decodedConnectionCorrection p w.1 w.2) (j a).angular) x :=
    analytic_lower_angular_remainder (j:=fun a=>(j a).angular) hM
      (analytic_decodedConnectionCorrection p _ _ hF hD) hj.point (hj.space 2) hj.sRate (hj.mixed 2)
  induction i using Fin.addCases (m:=10) (n:=3) with
  | left k =>
    simp only [analyticCKRHS,Fin.addCases_left,lowerGramRight]
    induction k using Fin.addCases (m:=4) (n:=6) with
    | left k =>
      simp only [Fin.addCases_left]
      cases k using Fin.cases with
      | zero => simpa only [Fin.cases_zero] using hg.gss.div_const (c:=2)
      | succ l => simpa only [Fin.cases_succ] using hg.a l
    | right k =>
      simp only [Fin.addCases_right]
      let a := (threeSpatialPairs k).1
      let b := (threeSpatialPairs k).2
      have hB := htwo.mul (targetPair_analytic p.κ (actual_mixed_lower_analytic p hj a hF)
        (actual_mixed_lower_analytic p hj b hF))
      have hC := htwo.mul (targetPair_analytic p.κ (targetCurvature_analytic hv (hx a) hv) (hx b))
      exact ((((hg.da a b).add (hg.da b a)).sub (hg.dss a b)).add hB).add hC
  | right k =>
    fin_cases k
    · exact hg.p
    · exact hg.py.neg.sub hL
    · exact hg.normal

theorem original_CK_actual_temporal_solved_joint_analytic (p : ChartParameters)
    {j : X→LowerCKJet} {g : X→CKForcing} {W : X→Tangent}
    (hj : AnalyticCKJetAt j x) (hg : AnalyticCKForcingAt g x) (hW : AnalyticTangent W x)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (j x).point)
    (hM : AnalyticAt ℝ (movingActualMark p) ((j x).point,(j x).spatialRate 2))
    (hD : (offsetDecodedMatrix p (j x).point).det≠0)
    (hA : (analyticCKMatrix p (j x) (W x)).det≠0) :
    AnalyticAt ℝ (fun a=>solvedOrdinaryCK p (j a) (g a) (W a)) x :=
  analytic_ordinary_CK_near_nonsingular p j g W
    (original_CK_actual_common_rows_joint_analytic p hj hW hF hM)
    (original_CK_actual_temporal_rhs_joint_analytic p hj hg hF hM hD)
    hA hF hD hj.point hj.sRate

#print axioms original_CK_actual_temporal_rhs_joint_analytic
#print axioms original_CK_actual_temporal_solved_joint_analytic
end SAQG.Sections.Gravity.MaterialGramConnection
