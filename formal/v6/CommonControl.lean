import RegisteredTilt
import Gravity.Section09ActualVisitingCurlRing
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1500000
set_option autoImplicit false

open ParameterCircle Metric Moving9 Moving9.Site
open SAQG.Sections.Gravity.Smooth9.RingMask SAQG.Sections.Gravity.Hamilton09
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)
open scoped ContDiff
set_option synthInstance.maxSize 1024

variable {ref : Reference} {n : ℕ}
  {Fz : ParameterStageRhs Unit} {Fx : ParameterStageRhs (Fin 2)} {Ft : ParameterStageRhs (Fin 3)}
  {X Z Y : JointLift→MovingInput} {v : JointTransverse→MovingInput} {V : JointTransverse→FieldOffsets}
  {Dz : StageInput zOriginalOrder (fun _=>yStage) Fz zPos (zData ref n)}
  {Dx : StageInput xOriginalOrder radialStages Fx (actualIncomingPosition xOriginalOrder Z) v}
  {Dt : StageInput tOriginalOrder temporalStages Ft (actualIncomingPosition tOriginalOrder X)
    (tData (physicalQuietParams ref ref.η) X V)}
  {rz rx rt : ℝ}





open SAQG.Sections.Gravity.MaterialCurl
set_option maxRecDepth 3700
attribute [local irreducible] Site.gram Site.nine Site.C Site.decoder Site.Γ Site.curl movingU movingLaboratory movingInv
def τpair (v : RingControls) : ℝ×ℝ := (v 0,v 1)
abbrev probe (p : ChartParameters) (Y : JointLift→MovingInput) (e : ℝ)
    (R : JointSpace→CorrectionBackgroundProfile) (τ : RingControls) :=
  jointSite p Y e (τpair τ) R
structure ReferenceData (p : ChartParameters) (Y : JointLift→MovingInput) (e : ℝ)
    (R : JointSpace→CorrectionBackgroundProfile) (a : ℝ) where
  Q : PhysicalFourthRing
  reg : PhysicalFourthRingRegular Q
  sameP : Q.p=p
  radius : 0<a
  normals : ∀ y∈initialAngularPeriod, ∀ᶠ q in 𝓝 (jointCut (0,y)), ContDiffAt ℝ ∞ R q ∧
    ∀ j,skewTraceless ((R q j).2)
  cut : ∀ τ : RingControls, ‖τ‖<a → ∀ y∈initialAngularPeriod,
    let L := probe p Y e R τ
    let z := jointCut (0,y)
    (L.gram z).det≠0 ∧ (L.nine z).det≠0 ∧ 0<(L.C z).det ∧
    (L.decoder z).det≠0 ∧ L.X z∈exactAnalyticReferenceTarget p ∧
    actualMovingMarkJet L.X (jointDirections 3) z∈exactAnalyticReferenceMark p
  visit : ∀ τ : RingControls,‖τ‖<a→PhysicalFourthRingVisit Q τ
  history : ∀ τ (h : ‖τ‖<a),(visit τ h).Y=StageOut Y (actualRingTiltPreparation e (τpair τ) 0)
  connection : ∀ τ (h : ‖τ‖<a) y, y∈initialAngularPeriod →
    let L := probe p Y e R τ
    materialPhysicalCurlRow jointDirections L.C L.Γ (jointCut (0,y))=(visit τ h).curl y

theorem select_common_controls {p : ChartParameters} {e a b : ℝ}
    {R : JointSpace→CorrectionBackgroundProfile} (D : ReferenceData p Y e R a)
    (small : |e|<b) :
    ∃ τ : RingControls, ‖τ‖<a ∧ ‖actualRingTiltPreparation e (τpair τ) 0‖<b ∧
      ZeroTilt p Y e (τpair τ) R := by
  have pb := lt_of_le_of_lt (abs_nonneg _) small
  obtain ⟨_,_,τ,v,hτ,m,m0,good⟩:=original_actual_visiting_ring_avoids_zero_curl
    D.Q D.reg (min a b) (lt_min D.radius pb) (fun w h=>⟨D.visit w (lt_min_iff.mp h).1⟩)
  obtain ⟨ta,tb⟩:=lt_min_iff.mp hτ
  have sz : ‖actualRingTiltPreparation e (τpair τ) 0‖<b := by
    unfold actualRingTiltPreparation τpair
    simp only [Prod.norm_def,norm_zero,max_lt_iff]
    exact ⟨pb,by simpa using small,(norm_le_pi_norm τ 0).trans_lt tb,(norm_le_pi_norm τ 1).trans_lt tb⟩
  refine ⟨τ,ta,sz,?_⟩
  refine ⟨?_,D.normals,fun y h=>(D.cut τ ta y h).2.2.2.2.1,fun y h=>(D.cut τ ta y h).2.2.2.2.2⟩
  intro y hy
  obtain ⟨g,nin,co,de,_⟩:=D.cut τ ta y hy
  refine ⟨g,nin,ne_of_gt co,de,?_⟩
  have eq : (D.visit τ ta).curl y = v.curl y :=
    (original_actual_visiting_ring_curl_is_same_affine D.Q D.reg (D.visit τ ta) y hy).trans
      (original_actual_visiting_ring_curl_is_same_affine D.Q D.reg v y hy).symm
  let L:=probe p Y e R τ
  unfold Site.curl
  change (∑ i,(materialPhysicalCurlRow jointDirections L.C L.Γ (jointCut (0,y)) i)^2) ≠ 0
  have H : materialPhysicalCurlRow jointDirections L.C L.Γ (jointCut (0,y))=v.curl y :=
    (D.connection τ ta y hy).trans eq
  rw [H]
  exact ne_of_gt (m0.trans_le (good y hy))
#print axioms select_common_controls
end
end SAQG.Sections.Gravity.MaterialExterior
