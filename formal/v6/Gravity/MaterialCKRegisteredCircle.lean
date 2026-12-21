import Gravity.MaterialCKAngularGlue
import Gravity.MaterialMovingSeamSplit

/-! Actual §9 circular gluing in the registered field coordinates. The
linear part of the physical return flips exactly the four off-block
offsets. The analytic overlap lemma supplies the *same* history on
the common full-circle tube; its actual compact field returns by W_s. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
open Set Filter Metric
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.CompactReference

def originalRegisteredOffsetTwist : FieldOffsets→L[ℝ]FieldOffsets :=
  LinearMap.toContinuousLinearMap {
    toFun := registeredDeckOffsets
    map_add' := by
      intro v w
      funext i
      fin_cases i <;> simp [registeredDeckOffsets,Pi.add_apply,add_comm]
    map_smul' := by
      intro c v
      funext i
      fin_cases i <;> simp [registeredDeckOffsets,Pi.smul_apply] }

theorem original_registered_offset_twist_involutive (v : FieldOffsets) :
    originalRegisteredOffsetTwist (originalRegisteredOffsetTwist v)=v := by
  change registeredDeckOffsets (registeredDeckOffsets v)=v
  funext i
  fin_cases i <;> simp [registeredDeckOffsets]

def actualHistoryInput (f : LiftedTube→FieldOffsets) (p : LiftedTube) : MovingInput :=
  ((p.1 0,p.1 1,p.1 2,p.2),f p)

theorem original_actual_history_input_has_deck {f : LiftedTube→FieldOffsets} {p : LiftedTube}
    (hf : f (materialAngularDeck p)=originalRegisteredOffsetTwist (f p)) :
    actualHistoryInput f (materialAngularDeck p)=registeredDeck (actualHistoryInput f p) := by
  unfold actualHistoryInput
  rw [hf]
  rfl

/-- For any exact stage's literal equation and compatible reading predicate,
local CK witnesses and germ uniqueness give a common analytic curve of
histories with exact physical y-return. The stage's measured matrix and
completion/forcing must obey the stated deck transport; it is not
inferred merely from having the right number of rows. -/
theorem original_actual_CK_registered_full_circle
    (par : ChartParameters) {Good : (LiftedTube→FieldOffsets)→LiftedTube→Prop}
    (hU : MaterialGermUnique Good) (hG : MaterialGoodGermLocal Good)
    (hDeck : MaterialCauchyDeckCovariance Good originalRegisteredOffsetTwist)
    (hExists : ∀ y : ℝ, ∃ A : MaterialAnalyticCauchyPatch Good, A.y=y) :
    ∃ (r : ℝ) (f : LiftedTube→FieldOffsets), 0<r ∧
      ∀ p∈ball (0:Lateral) r×ˢ(univ:Set ℝ),
        AnalyticAt ℝ f p ∧ Good f p ∧
        f (materialAngularDeck p)=originalRegisteredOffsetTwist (f p) ∧
        movingLaboratory par (actualHistoryInput f (materialAngularDeck p))=
          movingLaboratory par (actualHistoryInput f p) ∧
        movingU par (actualHistoryInput f (materialAngularDeck p))=
          movingU par (actualHistoryInput f p)*Ws := by
  obtain ⟨r,hr,hSub⟩ := original_CK_uniform_full_circle hDeck hExists
  refine ⟨r,gluedCauchy Good,hr,?_⟩
  intro p hp
  have hbasic := original_CK_analytic_glue hU hG p (hSub hp)
  have hf := original_CK_glue_true_deck hU hDeck (hSub hp)
  have hs := original_actual_history_input_has_deck hf
  have ht := literal_registered_field_right_return par (actualHistoryInput (gluedCauchy Good) p)
  rw [←hs] at ht
  exact ⟨hbasic.1,hbasic.2,hf,ht.1,ht.2⟩

#print axioms original_registered_offset_twist_involutive
#print axioms original_actual_history_input_has_deck
#print axioms original_actual_CK_registered_full_circle
end SAQG.Sections.Gravity.MaterialExterior
