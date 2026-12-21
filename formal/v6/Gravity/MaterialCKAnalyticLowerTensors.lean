import Gravity.MaterialCKAnalyticSolve
import Gravity.MaterialAnalyticMovingJets
import Gravity.MaterialLowerMarkAnalytics

/-! Literal §9 acceleration equations are analytic in their lower
jet and prescribed data at any point where the actual row matrix,
target decoder and marked angular length are admissible. -/
open Matrix Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialGramProjection
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 1500

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

structure AnalyticCKJetAt (j : X→LowerCKJet) (x : X) : Prop where
  point : AnalyticAt ℝ (fun q => (j q).point) x
  sRate : AnalyticAt ℝ (fun q => (j q).sRate) x
  space : ∀ i, AnalyticAt ℝ (fun q => (j q).spatialRate i) x
  space2 : ∀ i k, AnalyticAt ℝ (fun q => (j q).spatialSecond i k) x
  mixed : ∀ i, AnalyticAt ℝ (fun q => (j q).mixedSecond i) x

structure AnalyticCKForcingAt (g : X→CKForcing) (x : X) : Prop where
  gss : AnalyticAt ℝ (fun q => (g q).ds_gss) x
  a : ∀ i, AnalyticAt ℝ (fun q => (g q).a i) x
  da : ∀ i k, AnalyticAt ℝ (fun q => (g q).da i k) x
  dss : ∀ i k, AnalyticAt ℝ (fun q => (g q).dss_g i k) x
  p : AnalyticAt ℝ (fun q => (g q).registerP) x
  py : AnalyticAt ℝ (fun q => (g q).registerPY) x
  normal : AnalyticAt ℝ (fun q => (g q).completion) x

private theorem tangent_add_analytic {A B : X→Tangent}
    (hA : AnalyticTangent A x) (hB : AnalyticTangent B x) :
    AnalyticTangent (fun q => A q+B q) x :=
  ⟨fun i => (hA.1 i).add (hB.1 i),hA.2.add hB.2⟩

theorem targetCurvature_analytic {U V W : X→Tangent}
    (hu : AnalyticTangent U x) (hv : AnalyticTangent V x) (hw : AnalyticTangent W x) :
    AnalyticTangent (fun q => targetCurvature (U q) (V q) (W q)) x := by
  have hbr := (hu.2.mul hv.2).sub (hv.2.mul hu.2)
  refine ⟨fun _ => analyticAt_const,?_⟩
  exact (analyticAt_const : AnalyticAt ℝ (fun _ : X => (-1/4:ℝ)) x).smul
    ((hbr.mul hw.2).sub (hw.2.mul hbr))

theorem actual_spatial_lower_analytic (p : ChartParameters) {j : X→LowerCKJet}
    (hj : AnalyticCKJetAt j x) (i k : Fin 3)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (j x).point) :
    AnalyticTangent (fun q => actualLowerSpatial p (j q) i k) x :=
  tangent_add_analytic (targetVelocity_of_analytic_jet hF hj.point (hj.space2 i k))
    (secondForm_of_analytic_jet hF hj.point (hj.space i) (hj.space k))

theorem actual_mixed_lower_analytic (p : ChartParameters) {j : X→LowerCKJet}
    (hj : AnalyticCKJetAt j x) (i : Fin 3)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (j x).point) :
    AnalyticTangent (fun q => actualLowerMixed p (j q) i) x :=
  tangent_add_analytic (targetVelocity_of_analytic_jet hF hj.point (hj.mixed i))
    (secondForm_of_analytic_jet hF hj.point hj.sRate (hj.space i))

#print axioms targetCurvature_analytic
#print axioms actual_spatial_lower_analytic
#print axioms actual_mixed_lower_analytic
end
end SAQG.Sections.Gravity.MaterialGramConnection

