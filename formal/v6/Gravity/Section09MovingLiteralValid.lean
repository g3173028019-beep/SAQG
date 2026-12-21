import Gravity.Section09MovingLiteralDomain
import Gravity.Section09ActualCorrectionCommonDensity
import Gravity.Section09MovingMetric

/-! Exact conversion from finite current-field jets to the local handoff's
validity hypotheses. In particular the fourth-jet test is the true curl of
the differentiated current density, not an independent rank atom. -/
noncomputable section
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1200
namespace SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark Matrix.det
  actualMaterialMissingArray actualMaterialGramArray actualMaterialNineNormalMatrix
  correctionProfileCOuter correctionProfileCurlDenOuter actualMetricCurlDenominator

theorem original_valid_of_current_physical_fourth_jet (L : Site H)
    {O : Set H} {D E : Set MovingInput} {B : Set (MovingInput×MovingInput)}
    (hO : IsOpen O) (X : ContDiffOn ℝ ∞ L.X O) (R : ContDiffOn ℝ ∞ L.R O)
    (phys : ∀ q∈O,∀ j,skewTraceless (L.R q j).2)
    (F : SmoothPhysicalProfileChart L.p D)
    (decode : ∀ x∈E, AnalyticFieldAt (movingLaboratory L.p) (movingU L.p) (movingInv L.p) x)
    (Bo : IsOpen B) (mark : ContDiffOn ℝ ∞ (movingActualMark L.p) B)
    (good : MapsTo L.physicalFourthJet O (ringWholeProfileGuard L.p D E B)) :
    L.Valid O := by
  let Y := fun x=>(L.X x,L.R x)
  have readBasic {q : H} (hq : q∈O) :=
    L.physicalFourthJet_domain_and_axial hO X R phys decode Bo mark hq (good hq)
  have field : ∀ q∈O,MaterialSmoothFieldAt (movingLaboratory L.p) (movingU L.p) (movingInv L.p) (L.X q) :=
    fun q hq=>F _ (readBasic hq).2.1
  have core {q : H} (hq : q∈O) :
      actualCorrectionDirectionalJet L.d 2 Y q ∈ profileOpenC L.p D := by
    rw [←L.physicalFourthJet_second q]
    exact (good hq).1.1.1
  have ranks (q : H) (hq : q∈O) : (L.gram q).det≠0 ∧ (L.nine q).det≠0 ∧ (L.C q).det≠0 := by
    obtain ⟨_,g,n,c⟩ := original_actual_profile_jet_core_readback L.p L.X L.R L.d hO X R field hq
    have G : (profileOuterGram L.p (actualCorrectionDirectionalJet L.d 2 Y q)).det≠0 :=
      (core hq).1.1.2
    have N : (profileOuterNine L.p (actualCorrectionDirectionalJet L.d 2 Y q)).det≠0 :=
      (core hq).1.2
    have C : (correctionProfileCOuter L.p (actualCorrectionDirectionalJet L.d 2 Y q)).det≠0 :=
      (core hq).2
    rw [g] at G
    rw [n] at N
    rw [c] at C
    exact ⟨G,N,C⟩
  let Ω := actualMaterialDensityOmega L.d L.C L.Γ
  have ρ (i : Fin 4) : EqOn (fun q=>Ω q i)
      ((fun a=>correctionProfileDensityOuter L.p a i) ∘ actualCorrectionDirectionalJet L.d 3 Y) O :=
    original_literal_profile_density_eqOn L.p L.X L.R L.d hO X R field i
      (fun q hq=>(ranks q hq).1) (fun q hq=>(ranks q hq).2.1)
  refine ⟨hO,fun q hq=>?_⟩
  obtain ⟨dom,_,dec,ax⟩ := readBasic hq
  obtain ⟨G,N,C⟩ := ranks q hq
  have j3 : actualCorrectionDirectionalJet L.d 3 Y q ∈ profileOpenOmega L.p D := by
    change correctionJetValue (actualCorrectionDirectionalJet L.d 3 Y q)∈profileOpenC L.p D
    rw [original_actual_directional_jet_value]
    exact core hq
  have Sm (i : Fin 4) : DifferentiableAt ℝ (fun a=>correctionProfileDensityOuter L.p a i)
      (actualCorrectionDirectionalJet L.d 3 Y q) :=
    (original_profile_Omega_regular_smooth L.p D F _ j3 i).differentiableAt (by simp)
  have curlEq : correctionProfileCurlDenOuter L.p (L.physicalFourthJet q) = L.curl q := by
    unfold curl actualMetricCurlDenominator
    exact original_correction_profile_denominator_from_literal_density L.p Y L.d hO
      (X.prodMk R) hq Ω ρ Sm
  have cur : correctionProfileCurlDenOuter L.p (L.physicalFourthJet q)≠0 := (good hq).1.1.2
  rw [curlEq] at cur
  exact ⟨dom,G,N,C,dec,cur,ax⟩

#print axioms original_valid_of_current_physical_fourth_jet
end SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site
