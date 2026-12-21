import CK.QuietSheetMark
import Gravity.MaterialLowerMarkAnalytics
import Gravity.MaterialAnalyticConnectionDecode
/-! The literal zero-offset quiet sheet satisfies the actual earlier
second-order angular mark equation with its true lower remainder.
The register P forcing is selected as the reference covariant
acceleration's reading and differentiated along the genuine angle. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000

def quietStageMarkLower (q : Spacetime) (u : Spacetime) : LowerAngularJet MovingInput :=
  ⟨(q,0),equatorAngleDirection,0,(u,0),0⟩

def quietSpatialPReference (p : ChartParameters) (q : Spacetime) (u : Spacetime) : ℝ :=
  covectorP (movingActualMark p) ((q,0),equatorAngleDirection) (decodedConnectionCorrection p (q,0) (u,0))

def quietAngularSpacetime : Spacetime := (0,0,0,1)

theorem actual_quiet_sheet_satisfies_true_spatial_Q_remainder
    (p : ChartParameters) (x u : Spacetime)
    (hκ : 0<p.κ) (ha : p.a≠0) (hab : p.a^2+p.b^2=1) (hd : 0<p.d) (hn : p.d^2=3*p.κ/2)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (x,0))
    (hM : AnalyticAt ℝ (movingActualMark p) ((x,0),equatorAngleDirection))
    (hD : (offsetDecodedMatrix p (x,0)).det≠0) :
    localJetQ (movingActualMark p) (quietStageMarkLower x u) (decodedConnectionCorrection p (x,0) (u,0)) =
      -deriv (fun y : ℝ=>quietSpatialPReference p (x+y • quietAngularSpacetime) u) 0
      -localJetRemainder (movingActualMark p) (fun a=>decodedConnectionCorrection p a.1 a.2)
          (quietStageMarkLower x u) := by
  let q : MovingInput:=(x,0)
  let s : MovingInput:=(u,0)
  let y:=equatorAngleDirection
  let j:=quietStageMarkLower x u
  let M:=movingActualMark p
  let Γ:=fun a : MovingInput×MovingInput=>decodedConnectionCorrection p a.1 a.2
  let X : ℝ→MovingInput×MovingInput:=fun t=>(straight q s t,y)
  let V : ℝ→MovingInput×MovingInput:=fun _=>(s,0)
  let Z : ℝ→MovingInput×MovingInput:=fun t=>(straight q y t,y)
  let W : ℝ→MovingInput×MovingInput:=fun t=>(straight q y t,s)
  let A:=Γ ∘ W
  let b:=fun t : ℝ=>quietSpatialPReference p (x+t • quietAngularSpacetime) u
  have Q (d : MovingInput) (t : ℝ) : HasDerivAt (straight q d) d t := by
    have h := ((hasDerivAt_id t).smul_const d).const_add q
    change HasDerivAt (straight q d) (1 • d) t at h
    simpa only [one_smul] using h
  have Xd : ∀ t,HasDerivAt X (V t) t := fun t=>(Q s t).prodMk (hasDerivAt_const t y)
  have Zd : HasDerivAt Z (j.qy,j.qyy) 0 := (Q y 0).prodMk (hasDerivAt_const 0 y)
  have Wd : HasDerivAt W (j.qy,j.qsy) 0 := (Q y 0).prodMk (hasDerivAt_const 0 s)
  have Z0 : Z 0=(j.q,j.qy) := by simp [Z,straight,j,quietStageMarkLower,q,y]
  have W0 : W 0=(j.q,j.qs) := by simp [W,straight,j,quietStageMarkLower,q,s]
  have X0 : X 0=Z 0 := by simp [X,Z,straight]
  have Γd : DifferentiableAt ℝ Γ (j.q,j.qs) := (analytic_decodedConnectionCorrection p q s hF hD).differentiableAt
  have Ad : DifferentiableAt ℝ A 0 := (Γd.hasFDerivAt.comp_hasDerivAt_of_eq _ Wd W0.symm).differentiableAt
  have D : HasDerivAt V (A 0-Γ (W 0),deriv A 0-deriv (fun a=>Γ (W a)) 0) 0 := by
    have K : (A 0-Γ (W 0),deriv A 0-deriv (fun a=>Γ (W a)) 0)=(0:MovingInput×MovingInput) := by
      change ((Γ (W 0))-Γ (W 0),deriv (fun a=>Γ (W a)) 0-deriv (fun a=>Γ (W a)) 0)=_
      simp
    rw [K]
    exact hasDerivAt_const _ _
  have bE : (fun t=>covectorP M (Z t) (A t))=b := by
    funext t
    have e : straight q y t=((x+t • quietAngularSpacetime,0):MovingInput) := by simp [q,y,straight,equatorAngleDirection,quietAngularSpacetime]
    simp only [Z,W,A,Γ,Function.comp_def,e,M,b,quietSpatialPReference,y,s]
  have Mt : ∀ᶠ t in 𝓝 (0:ℝ),AnalyticAt ℝ M (X t) := by
    have C := (Xd 0).continuousAt.tendsto
    have Xq : X 0=(q,y) := by simp [X,straight]
    rw [Xq] at C
    exact C.eventually hM.eventually_analyticAt
  have PA : AnalyticAt ℝ (covectorP M) (j.q,j.qy) := by
    let L : ((MovingInput×MovingInput)→L[ℝ]ℝ)→L[ℝ](MovingInput→L[ℝ]ℝ) :=
      (ContinuousLinearMap.compL ℝ MovingInput (MovingInput×MovingInput) ℝ).flip
        (ContinuousLinearMap.inr ℝ MovingInput MovingInput)
    exact (L.analyticAt _).comp hM.fderiv
  have P := mark_order_two_normal_form M Γ Z W A b 0 0 j Mt (Eventually.of_forall Xd) X0 rfl Z0 Zd W0 Wd Γd
    PA.differentiableAt D Ad bE.eventuallyEq
  have S0 : straight q s 0=q := by simp [straight]
  have C : Tendsto (straight q s) (𝓝 (0:ℝ)) (𝓝 q) := by
    have E := (Q s 0).continuousAt.tendsto
    rw [S0] at E
    exact E
  have E0 : M ∘ X =ᶠ[𝓝 (0:ℝ)] fun _=>0 := by
    filter_upwards [C.eventually hF.compact.eventually_analyticAt] with t h
    have e : straight q s t=((x+t • u,0):MovingInput) := by simp [q,s,straight]
    rw [e] at h
    change movingActualMark p (straight q s t,equatorAngleDirection)=0
    rw [e]
    exact actual_quiet_sheet_mark_zero p (x+t • u) hκ ha hab hd hn h
  have Eder : deriv (M ∘ X)=ᶠ[𝓝 (0:ℝ)] fun _=>0 := by
    simpa only [deriv_const'] using E0.deriv
  have E1 := (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq Eder
  have E := P.unique E1
  have E' : localJetQ M j (decodedConnectionCorrection p q s)+deriv b 0+localJetRemainder M Γ j=0 := by
    have WA : A 0=decodedConnectionCorrection p q s := by simp [A,Γ,W,straight]
    rw [WA] at E
    exact E
  change localJetQ M j (decodedConnectionCorrection p q s)= -deriv b 0-localJetRemainder M Γ j
  linarith

#print axioms actual_quiet_sheet_satisfies_true_spatial_Q_remainder
end
end SAQG.Sections.Gravity.MaterialGramConnection
