import Gravity.Section09ActualCorrectionOutputLayout
import Gravity.Section09MovingLiteralValid
import Gravity.Section09MovingRingLiteralReadouts

/-! Turn the actual moving Valid Site and its checked fourth-jet guard
into all literal coefficient registrations. This does not refit the
normal profile or assert tame behavior by assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Quantum.CompactReference
open MaterialLinearExpression

section SmoothLayout
variable {H E I : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem FixedCorrectionLayout.Matches.smoothCoefficients (d : Fin 4→H) (X : H→E)
    {O : Set H} (o : IsOpen O) (s : ContDiffOn ℝ ∞ X O)
    {L : FixedCorrectionLayout E I} {A : MaterialLinearExpression H I}
    (m : FixedCorrectionLayout.Matches d X O L A) : A.SmoothCoefficients O := by
  induction L generalizing A with
  | zero => cases A <;> first | exact True.intro | exact False.elim m
  | slot j => cases A <;> first | exact True.intro | exact False.elim m
  | add L R ihL ihR =>
    cases A with
    | add A B => exact ⟨ihL m.1,ihR m.2⟩
    | _ => exact False.elim m
  | scale n K L ih =>
    cases A with
    | scale f A =>
      exact ⟨(K.smooth.comp (original_actual_directional_jet_smooth d X n o s) m.1.1).congr m.1.2,
        ih m.2⟩
    | _ => exact False.elim m
  | diff i L ih =>
    cases A with
    | diff v A =>
      change A.SmoothCoefficients O
      exact ih m.2
    | _ => exact False.elim m
end SmoothLayout

namespace Moving9.Site
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- This uses the identical carried profile and the identical source
directions in the local donor Site and existing fixed correction layout. -/
theorem original_current_valid_site_registers_fixed_correction_domains
    (L : Site H) {O : Set H} {D E : Set MovingInput} {B : Set (MovingInput×MovingInput)}
    (v : L.Valid O)
    (good : MapsTo L.physicalFourthJet O (ringWholeProfileGuard L.p D E B)) :
    ActualMovingProfileRegion L.p L.X L.R L.d O D ∧
    MapsTo L.X O (originalNativeDecoderSafe L.p E) ∧
    MapsTo (actualMovingMarkJet L.X (L.d 3)) O B ∧
    (∀ q∈O,actualMovingMarkAxialDet L.p L.X L.d q≠0) ∧
    ∀ q∈O,∀ j,movingRingLiteralDenominator L.p (L.physicalFourthJet q) j≠0 := by
  have X : ContDiffOn ℝ ∞ L.X O := fun q hq=>(v.2 q hq).1.sx.contDiffWithinAt
  have R : ContDiffOn ℝ ∞ L.R O := contDiffOn_pi.mpr fun j q hq=>
    ((v.2 q hq).1.sr j).contDiffWithinAt
  have basic {q : H} (hq : q∈O) :
      L.X q∈D ∧ L.X q∈originalNativeDecoderSafe L.p E ∧
      actualMovingMarkJet L.X (L.d 3) q∈B := by
    let a := L.physicalFourthJet q
    obtain ⟨core,_,_,atDecoder,decoderRank,atMark,_⟩ :=
      original_ring_guard_all_literal_atoms L.p D E B a (good hq)
    have X2 : ringProfileNativeSecond a=actualCorrectionDirectionalJet L.d 2 L.X q := by
      unfold ringProfileNativeSecond
      rw [show ringProfileSecond a=actualCorrectionDirectionalJet L.d 2 (fun x=>(L.X x,L.R x)) q
        from L.physicalFourthJet_second q]
      unfold correctionProfileXJet
      exact (original_actual_background_profile_is_same_jet L.d L.X L.R 2 v.1 X R hq).1
    have value : profileTargetBase (ringProfileSecond a)=L.X q := by
      change correctionNativeBase (correctionJetValue (ringProfileNativeSecond a))=L.X q
      rw [X2,original_actual_directional_jet_value]
      rfl
    have seed : ringNativeMarkSeed a=actualMovingMarkJet L.X (L.d 3) q := by
      unfold ringNativeMarkSeed
      rw [X2,original_actual_directional_jet_value,correction_native_mark_seed_exact]
    exact ⟨value ▸ core.1.1.1, ⟨value ▸ atDecoder,value ▸ decoderRank⟩,seed ▸ atMark⟩
  refine ⟨⟨v.1,X,R,fun _ hq=>(basic hq).1,?_,?_,?_,?_⟩,
    fun _ hq=>(basic hq).2.1,fun _ hq=>(basic hq).2.2,
    fun q hq=>(v.2 q hq).2.axial,?_⟩
  · exact fun q hq=>(v.2 q hq).2.gram
  · exact fun q hq=>(v.2 q hq).2.nine
  · exact fun q hq=>(v.2 q hq).2.cofactor
  · exact fun q hq=>(v.2 q hq).2.curl
  · exact fun q hq j=>original_moving_ring_literal_denominator_nonzero L.p D E B
      (L.physicalFourthJet q) (good hq) j

/-- The literal material and axial expressions required by the packed
donor dictionary have smooth atoms at every current state in this
guard. These are consequences of the actual matched finite layouts. -/
theorem original_valid_actual_donor_coefficient_smoothness
    (L : Site H) {O : Set H} {D E : Set MovingInput} {B : Set (MovingInput×MovingInput)}
    (v : L.Valid O) (good : MapsTo L.physicalFourthJet O (ringWholeProfileGuard L.p D E B))
    (hD : IsOpen D) (P : SmoothPhysicalProfileChart L.p D) (hE : IsOpen E)
    (Q : ∀ q∈E,AnalyticFieldAt (movingLaboratory L.p) (movingU L.p) (movingInv L.p) q)
    (hB : IsOpen B) (M : ContDiffOn ℝ ∞ (movingActualMark L.p) B) :
    (∀ ell,(actualMovingRegisteredCorrectionXExpression L.p L.X L.d L.N
      (fun _=>1) ell).SmoothCoefficients O) ∧
    (∀ i,(actualMovingRegisteredCorrectionAxialExpression L.p L.X L.d L.N
      (fun _=>1) i).SmoothCoefficients O) := by
  obtain ⟨reg,decoder,mark,rank,_⟩ :=
    L.original_current_valid_site_registers_fixed_correction_domains v good
  constructor
  · intro ell
    have mat := original_actual_material_output_fixed_layout L.p D hD P E hE Q B hB M
      (fun _ : H=>(0:MovingInput)) (fun _ : H=>(0:MaterialSmallMatrix))
      (fun _ : H=>(1:ℝ)) (fun _ : H=>(1:ℝ))
      reg decoder mark rank contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const ell
    have sY : ContDiffOn ℝ ∞ (fun q : H=>((L.X q,L.R q),
      ((0:MovingInput),((0:MaterialSmallMatrix),((1:ℝ),(1:ℝ)))))) O :=
      (reg.X_smooth.prodMk reg.R_smooth).prodMk contDiffOn_const
    exact FixedCorrectionLayout.Matches.smoothCoefficients L.d _ v.1 sY mat
  · intro i
    have ax := original_live_actual_axial_fixed_layout L.p D hD P E hE Q B hB M
      reg decoder mark rank i
    exact FixedCorrectionLayout.Matches.smoothCoefficients L.d _ v.1
      (reg.X_smooth.prodMk reg.R_smooth) ax

#print axioms FixedCorrectionLayout.Matches.smoothCoefficients
#print axioms original_current_valid_site_registers_fixed_correction_domains
#print axioms original_valid_actual_donor_coefficient_smoothness
end Moving9.Site
end SAQG.Sections.Gravity.MaterialGramConnection
