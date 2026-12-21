import Gravity.Section09SameActualCKLowerReadout
import Gravity.Section09ActualCorrectedNormalNativeRank

/-! Original §9 angular ring: impose the actual regular CK preparation
and analytic visiting family on a common physical tube. The reference
Cramer/normal matrices and exceptional curve then belong to the same
baseline fields, independently of the visiting control. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Quantum.MaterialExtrinsic
open SAQG.Sections.Gravity.MaterialExterior SAQG.Sections.Gravity.MaterialCurl
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialCKFirstOrder SAQG.Sections.Gravity.MaterialCKActualFirstOrder
open Set Filter Matrix MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Operator Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

structure PhysicalFourthRing where
  p : ChartParameters
  X : TX StageSpace→MovingInput
  normalCompletion : TX StageSpace→Tangent
  normalCarried : TX StageSpace→Fin 9→Tangent
  forcing : TX StageSpace→CKForcing
  symbols : MaterialSymbols (TX StageSpace)
  K : Set StageSpace
  I : Set ℝ
  angle : ℝ→StageSpace

def PhysicalFourthRing.readout (Q : PhysicalFourthRing) : ActualFourthAngularInput (TX StageSpace) where
  F := movingLaboratory Q.p ∘ Q.X
  U := movingU Q.p ∘ Q.X
  Ui := movingInv Q.p ∘ Q.X
  N := Q.normalCarried
  dir := fourthBasis temporalStages
  Γ := Q.symbols
  parameters := Q.p
  point := fun y=>(0,Q.angle y)
  lower := fun y=>actualTemporalHistoryLower Q.X (0,Q.angle y)
  completion := fun y=>Q.normalCompletion (0,Q.angle y)

structure PhysicalFourthRingRegular (Q : PhysicalFourthRing) : Prop where
  I₀ : 0∈Q.I
  IO : IsOpen Q.I
  KO : IsOpen Q.K
  angleMem : ∀ y∈angularRing,Q.angle y∈Q.K
  AX : AnalyticOnNhd ℝ Q.X (Q.I×ˢ Q.K)
  XE : ∀ z∈Q.I×ˢ Q.K,CKSecondOrderAt temporalStages
    (actualTemporalCkRhs Q.p Q.forcing Q.normalCompletion) Q.X z
  FA : ∀ x∈Q.K,AnalyticAt ℝ (flatRhs (actualTemporalCkRhs Q.p Q.forcing Q.normalCompletion))
    (readArgs temporalStages (state (physExt temporalStages Q.X) (0,x)))
  PX : ∀ z∈Q.I×ˢ Q.K,AnalyticFieldAt (movingLaboratory Q.p) (movingU Q.p) (movingInv Q.p) (Q.X z)
  FN : ∀ (i : Fin 9) z,z∈Q.I×ˢ Q.K→AnalyticTangent (fun w=>Q.normalCarried w i) z
  hΓ : ∀ y∈angularRing,∀ i j k,ContDiffAt ℝ ∞ (fun z=>Q.symbols z i j k) (0,Q.angle y)
  ndM : ∀ y∈angularRing,
    ((fourthNativeFields Q.p Q.X Q.normalCarried).normalM Q.p.κ (fourthBasis temporalStages) (0,Q.angle y)).det≠0
  regular : ∀ y∈angularRing,
    (Q.readout.Cfield (Q.readout.point y)).det≠0 ∧ (Q.readout.D y).det≠0 ∧
    (analyticCKMatrix Q.p (Q.readout.lower y) (Q.readout.completion y)).det≠0 ∧
    (Matrix.of (fun i j : Fin 3=>targetPair Q.p.κ (Q.readout.E y j) (Q.readout.E y i))).det≠0
  priorSpatial : ∀ y∈angularRing,∀ A i j : Fin 3,targetPair Q.p.κ (Q.readout.E y A)
    ((fourthNativeFields Q.p Q.X Q.normalCarried).B (fourthBasis temporalStages)
      (0,Q.angle y) i.succ j.succ)=0
  nativeFrames : ∀ y∈angularRing,
    AnalyticAt ℝ (movingU Q.p) (Q.readout.lower y).point ∧
    (∀ i,skewTraceless (Q.readout.E y i).2) ∧
    (offsetDecodedMatrix Q.p (Q.readout.lower y).point).det≠0 ∧
    (∀ i,lowerGramLeft Q.p (Q.readout.lower y) (Q.readout.E y i)=0)
  f1 : ∀ i,ContDiffOn ℝ 1 (fun y=>Q.readout.f y i) angularRing
  coeff : ∀ y∈angularRing,MaterialSmoothRows (fun w=>Q.readout.Cfield (Q.readout.point w)) y ∧
    MaterialSmoothRows Q.readout.D y ∧
    (∀ (v : RingControls) i,ContDiffAt ℝ ∞ (fun w=>(Q.readout.J w v) i) y)

structure PhysicalFourthRingVisit (Q : PhysicalFourthRing) (τ : RingControls) where
  Y : TX StageSpace→MovingInput
  normals : TX StageSpace→Fin 9→Tangent
  AY : AnalyticOnNhd ℝ Y (Q.I×ˢ Q.K)
  YE : ∀ z∈Q.I×ˢ Q.K,CKSecondOrderAt temporalStages
    (actualTemporalCkRhs Q.p (temporalQuadraticForcing Q.forcing (τ 0,τ 1)) Q.normalCompletion) Y z
  R : ∀ z∈Q.I×ˢ Q.K,TemporalControlRegular Q.p Q.normalCompletion Y z
  C : ∀ x∈Q.K,Q.X (0,x)=Y (0,x)
  V : ∀ x∈Q.K,readPartial Q.X evolutionAxis (0,x)=readPartial Y evolutionAxis (0,x)
  FN : ∀ (i : Fin 9) z,z∈Q.I×ˢ Q.K→AnalyticTangent (fun w=>normals w i) z
  Nlow : ∀ i,MaterialSameCutJets Q.K (fun z=>normals z i) (fun z=>Q.normalCarried z i) 2

def PhysicalFourthRingVisit.curl {Q : PhysicalFourthRing} {τ : RingControls}
    (visit : PhysicalFourthRingVisit Q τ) (y : ℝ) : SpatialCurl :=
  materialPhysicalCurlRow (fourthBasis temporalStages)
    ((fourthNativeFields Q.p visit.Y visit.normals).C Q.p.κ (fourthBasis temporalStages))
    Q.symbols (0,Q.angle y)

theorem original_actual_visiting_ring_curl_is_same_affine (Q : PhysicalFourthRing)
    (H : PhysicalFourthRingRegular Q) {τ : RingControls} (visit : PhysicalFourthRingVisit Q τ)
    (y : ℝ) (hy : y∈angularRing) :
    visit.curl y=Q.readout.f y+Q.readout.G y *ᵥ τ := by
  let x := Q.angle y
  have hx : x∈Q.K := H.angleMem y hy
  have L := (original_actual_temporal_quadratic_controls_fourth_jet Q.p Q.forcing Q.normalCompletion
    (τ 0,τ 1) Q.I Q.K H.I₀ H.IO H.KO Q.X visit.Y H.AX visit.AY H.XE visit.YE visit.R H.FA visit.C visit.V).1
  have E := original_actual_CK_lower_readout_same_on_cut Q.X visit.Y H.KO
    (fun w hw=>H.AX _ ⟨H.I₀,hw⟩) (fun w hw=>visit.AY _ ⟨H.I₀,hw⟩)
    (fun n hn w hw=>L n (hn.trans (by decide : (1:ℕ)≤3)) w hw) x hx
  obtain ⟨ndC,ndD,_,_⟩ := H.regular y hy
  have A := original_actual_temporal_CK_controls_yield_affine_curl Q.p Q.forcing Q.normalCompletion
    τ Q.I Q.K H.I₀ H.IO H.KO Q.X visit.Y H.AX visit.AY H.XE visit.YE visit.R H.FA
    visit.C visit.V H.PX Q.normalCarried visit.normals H.FN visit.FN visit.Nlow
    x hx Q.symbols (H.hΓ y hy) (H.ndM y hy) ndC ndD (H.priorSpatial y hy)
  have B := A.2.2
  change visit.curl y-Q.readout.f y=
    (actualFourthJetCurlMatrix (Q.readout.Cfield (Q.readout.point y)) (Q.readout.D y)
      ((actualNativeComplementNormalProjection Q.p.κ (Q.readout.E y)).comp
        (originalNativeFourthTangent Q.p (actualTemporalHistoryLower visit.Y (0,x))
          (Q.readout.completion y)))) *ᵥ τ at B
  rw [E] at B
  change visit.curl y-Q.readout.f y=Q.readout.G y *ᵥ τ at B
  exact (sub_eq_iff_eq_add.mp B).trans (add_comm _ _)

theorem original_actual_visiting_ring_avoids_zero_curl (Q : PhysicalFourthRing)
    (H : PhysicalFourthRingRegular Q) (r : ℝ) (hr : 0<r)
    (visit : ∀ τ : RingControls,‖τ‖<r→Nonempty (PhysicalFourthRingVisit Q τ)) :
    (∀ y∈angularRing,Function.Injective (Q.readout.G y).mulVec) ∧
    volume (angularCurlBad Q.readout.f Q.readout.G)=0 ∧
    ∃ (τ : RingControls) (visit : PhysicalFourthRingVisit Q τ),‖τ‖<r ∧
      ∃ m>0,∀ y∈angularRing,m≤∑ i,(visit.curl y i)^2 := by
  have Ex (y : ℝ) (hy : y∈angularRing) :
      ∃ e : Fin 3→FieldOffsets,
      (∀ i,offsetTangentLinear Q.p (Q.readout.lower y).point (e i)=Q.readout.E y i) ∧
        ∀ i (j : Fin 10),actualCKMap Q.p (Q.readout.lower y) (Q.readout.completion y)
          (e i) (Fin.castAdd 3 j)=0 := by
    obtain ⟨U,body,dec,orth⟩ := H.nativeFrames y hy
    exact original_actual_corrected_fourth_normal_decode Q.p (Q.readout.lower y)
      (Q.readout.completion y) (Q.readout.E y) U body dec orth
  obtain ⟨rank,bad,found⟩ := original_actual_native_fourth_control_compact_exception Q.readout H.f1 H.regular Ex H.coeff
  obtain ⟨τ,hτ,m,hm,V⟩ := found r hr
  obtain ⟨v⟩ := visit τ hτ
  refine ⟨rank,bad,τ,v,hτ,m,hm,?_⟩
  intro y hy
  rw [original_actual_visiting_ring_curl_is_same_affine Q H v y hy]
  exact V y hy

#print axioms original_actual_visiting_ring_curl_is_same_affine
#print axioms original_actual_visiting_ring_avoids_zero_curl
end
end SAQG.Sections.Gravity.MaterialGramConnection
