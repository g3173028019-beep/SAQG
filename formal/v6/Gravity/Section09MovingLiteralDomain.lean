import Gravity.Section09MovingOpen
import Gravity.Section09WholePhysicalRingProfileGuard

/-! The handoff Site is the actual earlier moving finite-jet profile. Read
its domain and axial denominator at the same point, not at the reference. -/
noncomputable section
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 1200
namespace SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark
  offsetDecodedMatrix correctionProfileXJet correctionNativeAxialDenOuter actualMovingMarkAxialDet

def physicalFourthJet (L : Site H) : H → ProfileJet4 :=
  actualCorrectionDirectionalJet L.d 4 (fun x=>(L.X x,L.R x))

theorem physicalFourthJet_second (L : Site H) (q : H) :
    ringProfileSecond (L.physicalFourthJet q) =
      actualCorrectionDirectionalJet L.d 2 (fun x=>(L.X x,L.R x)) q := by
  unfold physicalFourthJet ringProfileSecond
  rw [original_actual_directional_jet_value,original_actual_directional_jet_value]

theorem physicalFourthJet_domain_and_axial (L : Site H)
    {O : Set H} {D E : Set MovingInput} {B : Set (MovingInput×MovingInput)}
    (hO : IsOpen O) (X : ContDiffOn ℝ ∞ L.X O) (R : ContDiffOn ℝ ∞ L.R O)
    (phys : ∀ q∈O,∀ j,skewTraceless (L.R q j).2)
    (decode : ∀ x∈E, AnalyticFieldAt (movingLaboratory L.p) (movingU L.p) (movingInv L.p) x)
    (Bo : IsOpen B) (mark : ContDiffOn ℝ ∞ (movingActualMark L.p) B)
    {q : H} (hq : q∈O) (guard : L.physicalFourthJet q∈ringWholeProfileGuard L.p D E B) :
    L.Domain q ∧ L.X q∈D ∧ (L.decoder q).det≠0 ∧ L.axial q≠0 := by
  let a := L.physicalFourthJet q
  obtain ⟨core,_,_,decTo,decRank,markTo,ax⟩ :=
    original_ring_guard_all_literal_atoms L.p D E B a guard
  have X2 : ringProfileNativeSecond a=actualCorrectionDirectionalJet L.d 2 L.X q := by
    unfold ringProfileNativeSecond
    rw [show ringProfileSecond a=actualCorrectionDirectionalJet L.d 2 (fun x=>(L.X x,L.R x)) q
      from L.physicalFourthJet_second q]
    unfold correctionProfileXJet
    exact (original_actual_background_profile_is_same_jet L.d L.X L.R 2 hO X R hq).1
  have target : profileTargetBase (ringProfileSecond a) = L.X q := by
    change correctionNativeBase (correctionJetValue (ringProfileNativeSecond a))=L.X q
    rw [X2,original_actual_directional_jet_value]
    rfl
  have tarTo : L.X q∈D := target ▸ core.1.1.1
  rw [target] at decTo decRank
  have markSeed : ringNativeMarkSeed a=actualMovingMarkJet L.X (L.d 3) q := by
    unfold ringNativeMarkSeed
    rw [X2,original_actual_directional_jet_value,correction_native_mark_seed_exact]
  rw [markSeed] at markTo
  have M := (mark _ markTo).contDiffAt (Bo.mem_nhds markTo)
  have A := (original_native_axial_factor_outer_exact L.p L.X L.d hO X hq M 0).1
  rw [X2,A] at ax
  refine ⟨⟨(X q hq).contDiffAt (hO.mem_nhds hq),?_,phys q hq,decode _ decTo,M⟩,
    tarTo,decRank,ax⟩
  intro j
  exact (contDiffOn_pi.mp R j q hq).contDiffAt (hO.mem_nhds hq)

#print axioms physicalFourthJet_second
#print axioms physicalFourthJet_domain_and_axial
end SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site
