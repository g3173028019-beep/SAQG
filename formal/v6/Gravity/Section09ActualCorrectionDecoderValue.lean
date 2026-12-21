import Gravity.Section09ActualCorrectionFixedKernel
import Gravity.MaterialActualTameNativeDecode

/-! Decoder entries are a literal zero-order chart law. Keeping the
value-map proof separate prevents reducing the analytic determinant and
the thirteen-dimensional inverse just to check coercions. -/
noncomputable section
open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def FixedCorrectionKernel.fromValue (G : E→ℝ) (U : Set E)
    (hU : IsOpen U) (sG : ContDiffOn ℝ ∞ G U) : FixedCorrectionKernel E 0 :=
  let V : CorrectionJet E 0→E := fun J=>J (fun _=>0)
  let C : ContDiff ℝ ∞ V := contDiff_apply ℝ (fun _ : Fin 0→Fin 5=>E) _
  ⟨G ∘ V,V ⁻¹' U,hU.preimage C.continuous,sG.comp C.contDiffOn (fun _ h=>h)⟩

theorem FixedCorrectionKernel.fromValue_registers (G : E→ℝ) (U : Set E)
    (hU : IsOpen U) (sG : ContDiffOn ℝ ∞ G U) {d : Fin 4→H} {X : H→E} {O : Set H}
    (into : MapsTo X O U) :
    (fromValue G U hU sG).Registers d X O (G ∘ X) :=
  ⟨into,fun _ _=>rfl⟩

def originalNativeDecoderSafe (p : ChartParameters) (D : Set MovingInput) : Set MovingInput :=
  D ∩ (fun q=>(offsetDecodedMatrix p q).det) ⁻¹' ({0}ᶜ : Set ℝ)

theorem original_native_decoder_safe_open (p : ChartParameters) (D : Set MovingInput)
    (hD : IsOpen D)
    (F : ∀ q∈D,AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q) :
    IsOpen (originalNativeDecoderSafe p D) := by
  have C : ContinuousOn (fun q=>(offsetDecodedMatrix p q).det) D := fun q hq=>
    (original_actual_decoder_matrix_smooth p q (F q hq)).det.continuousAt.continuousWithinAt
  exact C.isOpen_inter_preimage hD isClosed_singleton.isOpen_compl

def originalNativeDecoderInverseEntry (p : ChartParameters) (i j : Fin 13) (q : MovingInput) : ℝ :=
  (offsetDecodedMatrix p q)⁻¹ i j

theorem original_native_decoder_inverse_entry_smooth (p : ChartParameters) (D : Set MovingInput)
    (F : ∀ q∈D,AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (i j : Fin 13) :
    ContDiffOn ℝ ∞ (originalNativeDecoderInverseEntry p i j) (originalNativeDecoderSafe p D) :=
  fun q hq=>(((original_actual_decoder_matrix_smooth p q (F q hq.1)).inv hq.2) i j).contDiffWithinAt

def originalNativeFixedDecoder (p : ChartParameters) (D : Set MovingInput) (hD : IsOpen D)
    (F : ∀ q∈D,AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (i j : Fin 13) : FixedCorrectionKernel MovingInput 0 :=
  FixedCorrectionKernel.fromValue (originalNativeDecoderInverseEntry p i j) (originalNativeDecoderSafe p D)
    (original_native_decoder_safe_open p D hD F) (original_native_decoder_inverse_entry_smooth p D F i j)

theorem original_native_fixed_decoder_literal (p : ChartParameters) (D : Set MovingInput) (hD : IsOpen D)
    (F : ∀ q∈D,AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q) (i j : Fin 13)
    {d : Fin 4→H} {X : H→MovingInput} {O : Set H}
    (r : MapsTo X O (originalNativeDecoderSafe p D)) :
    (originalNativeFixedDecoder p D hD F i j).Registers d X O
      (originalNativeDecoderInverseEntry p i j ∘ X) :=
  FixedCorrectionKernel.fromValue_registers _ _ _ _ r

#print axioms original_native_decoder_inverse_entry_smooth
#print axioms original_native_fixed_decoder_literal
end SAQG.Sections.Gravity.MaterialGramConnection
