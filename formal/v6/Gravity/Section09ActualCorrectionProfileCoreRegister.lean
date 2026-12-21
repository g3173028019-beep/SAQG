import Gravity.Section09ActualCorrectionProfileCurlAtom

/-! Current native rank assumptions give the raw profile-jet registry
required by the masked Fourier coefficient estimate, with a literal
atomic curl ratio (not a separately supplied coefficient function). -/
noncomputable section
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 1000
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] Matrix.det movingLaboratory movingU movingInv nativeCorrectionSlotsOuter
  profileOuterGram profileOuterNine correctionProfileCOuter actualMaterialGramArray
  actualMaterialNineNormalMatrix actualMaterialMissingArray

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_actual_profile_jet_core_readback
    (p : ChartParameters) (X : H→MovingInput) (R : H→CorrectionBackgroundProfile)
    (d : Fin 4→H) {O : Set H} (hO : IsOpen O)
    (sX : ContDiffOn ℝ ∞ X O) (sR : ContDiffOn ℝ ∞ R O)
    (F : ∀ x∈O,MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X x))
    {q : H} (hq : q∈O) :
    let lab := movingLaboratory p∘X
    let U := movingU p∘X
    let Ui := movingInv p∘X
    let N := nativeCorrectionProjectedProfile p X d R
    let a := actualCorrectionDirectionalJet d 2 (fun x=>(X x,R x)) q
    profileTargetBase a=X q ∧
    profileOuterGram p a=actualMaterialGramArray p.κ lab U Ui d q ∧
    profileOuterNine p a=actualMaterialNineNormalMatrix p.κ lab U Ui q d (N q) ∧
    correctionProfileCOuter p a=actualMaterialMissingArray p.κ lab U Ui q d (N q) := by
  intro lab U Ui N a
  have Xb := (original_actual_background_profile_is_same_jet d X R 2 hO sX sR hq).1
  have XJ : correctionProfileXJet a=actualCorrectionDirectionalJet d 2 X q := Xb
  have RJ : correctionProfileReadout a=R q := rfl
  have eq := original_native_correction_slots_outer_exact p X d hO sX F hq
  have E := original_actual_native_moving_cofactors_exact p.κ lab U Ui d (R q) q
  refine ⟨?_,?_,?_,original_actual_correction_profile_C_exact p X R d hO sX sR F hq⟩
  · unfold profileTargetBase
    rw [XJ,original_actual_directional_jet_value]
    rfl
  · unfold profileOuterGram
    rw [XJ,eq]
    exact E.1
  · unfold profileOuterNine
    rw [XJ,RJ,eq]
    exact E.2.1

#print axioms original_actual_profile_jet_core_readback
end SAQG.Sections.Gravity.MaterialGramConnection
