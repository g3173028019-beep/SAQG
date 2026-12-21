import Gravity.Section09ActualCorrectionFixedLayout
import Gravity.Section09ActualCorrectionCommonMatrix
import Gravity.Section09ActualCorrectionCommonDirection
import Gravity.Section09ActualCorrectionCommonProfile
import Gravity.Section09ActualCorrectionRegisteredLift
import Gravity.Section09ActualCorrectionDecoderValue

/-! Fixed cross-state layout of the exact original cofactor correction.
Only names for previously proved physical coefficients appear in the
layout; each native forcing word is the ordinary ordered derivative. -/
noncomputable section
open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open FixedCorrectionLayout

abbrev OriginalMetricLayout := FixedCorrectionLayout CorrectionProfileBase (Fin 4 × Fin 4)
variable (p : ChartParameters) (D : Set MovingInput) (hD : IsOpen D) (F : SmoothPhysicalProfileChart p D)
local notation "K" => commonNativeProfileMatrix p D hD F

def commonOriginalMetricTraceLayout : OriginalMetricLayout :=
  .scale 0 (FixedCorrectionKernel.const (1/2)) (FixedCorrectionLayout.finSum 4 fun i=>
    FixedCorrectionLayout.finSum 4 fun j=>.scale 2 (K (.missing i j)) (.slot (i,j)))

def commonOriginalMetricPotentialLayout (i : Fin 3) : OriginalMetricLayout :=
  .scale 4 (commonNativeProfileCurl p D hD F i) (commonOriginalMetricTraceLayout p D hD F)

def commonOriginalMetricCurrentLayout (i : Fin 4) : OriginalMetricLayout :=
  let P := commonOriginalMetricPotentialLayout p D hD F
  let Ω := commonNativeProfileDensity p D hD F
  Fin.cases
    (FixedCorrectionLayout.finSum 3 fun j=>.add (.diff j.succ (P j)) (.scale 3 (Ω j.succ) (P j)))
    (fun j=>.scale 0 (FixedCorrectionKernel.const (-1)) (.add (.diff 0 (P j)) (.scale 3 (Ω 0) (P j)))) i

def commonOriginalMetricLowerLayout (i : Fin 4) : OriginalMetricLayout :=
  FixedCorrectionLayout.finSum 4 fun j=>.scale 2 (K (.missingInv i j))
    (commonOriginalMetricCurrentLayout p D hD F j)

def commonOriginalMetricCovLayout (i j : Fin 4) : OriginalMetricLayout :=
  let L := commonOriginalMetricLowerLayout p D hD F
  .add (.diff i (L j)) (.scale 0 (FixedCorrectionKernel.const (-1))
    (FixedCorrectionLayout.finSum 4 fun k=>.scale 2 (K (.gamma k i j)) (L k)))

def commonOriginalMetricResidualLayout (i : Fin 9) : OriginalMetricLayout :=
  let c := commonOriginalMetricCovLayout p D hD F
  let l := materialNineMetricPair i
  .add (.slot l) (.scale 0 (FixedCorrectionKernel.const (-1)) (.add (c l.1 l.2) (c l.2 l.1)))

def commonOriginalMetricScalarLayout (ell : Tangent→L[ℝ]ℝ) : OriginalMetricLayout :=
  .add (FixedCorrectionLayout.finSum 4 fun j=>
      .scale 2 (commonNativeProfileDirection p D hD F ell (.inl j))
        (FixedCorrectionLayout.finSum 4 fun k=>.scale 2 (K (.gramInv j k))
          (commonOriginalMetricLowerLayout p D hD F k)))
    (FixedCorrectionLayout.finSum 9 fun j=>.scale 2 (commonNativeProfileDirection p D hD F ell (.inr j))
      (FixedCorrectionLayout.finSum 9 fun k=>.scale 2 (K (.normalInv j k))
        (commonOriginalMetricResidualLayout p D hD F k)))

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {X : H→MovingInput} {R : H→CorrectionBackgroundProfile}
  {d : Fin 4→H} {O : Set H}
variable (regP : ActualMovingProfileRegion p X R d O D)
include regP
local notation "Y" => (fun q => (X q,R q))
local notation "C" => movingProfileC p X R d
local notation "Γ" => movingProfileΓ p X d
local notation "fit" => Matches d Y O

private theorem original_live_trace_match :
    fit (commonOriginalMetricTraceLayout p D hD F) (actualMetricTraceExpression C) :=
  ⟨FixedCorrectionKernel.const_registers (1/2) d Y O,
    matches_finSum d Y O 4 _ _ (fun i=>matches_finSum d Y O 4 _ _ (fun j=>
      ⟨regP.commonMatrix hD F (.missing i j),rfl⟩))⟩

private theorem original_live_potential_match (j : Fin 3) :
    fit (commonOriginalMetricPotentialLayout p D hD F j)
      (.scale (actualMetricCurlRatio d C Γ j) (actualMetricTraceExpression C)) :=
  ⟨regP.commonCurl hD F j,original_live_trace_match p D hD F regP⟩

private theorem original_live_current_match (i : Fin 4) :
    fit (commonOriginalMetricCurrentLayout p D hD F i) (actualMetricCurrentExpression d C Γ i) := by
  let H := original_live_potential_match p D hD F regP
  cases i using Fin.cases with
  | zero =>
    simp only [commonOriginalMetricCurrentLayout,actualMetricCurrentExpression,Fin.cases_zero]
    apply matches_finSum
    intro j
    exact ⟨⟨rfl,H j⟩,⟨regP.commonOmega hD F j.succ,H j⟩⟩
  | succ j =>
    exact ⟨FixedCorrectionKernel.const_registers (-1) d Y O,
      ⟨⟨rfl,H j⟩,⟨regP.commonOmega hD F 0,H j⟩⟩⟩

private theorem original_live_lower_match (i : Fin 4) :
    fit (commonOriginalMetricLowerLayout p D hD F i) (actualMetricLoweredExpression d C Γ i) :=
  matches_finSum d Y O 4 _ _ (fun j=>
    ⟨regP.commonMatrix hD F (.missingInv i j),original_live_current_match p D hD F regP j⟩)

private theorem original_live_cov_match (i j : Fin 4) :
    fit (commonOriginalMetricCovLayout p D hD F i j) (actualMetricCovariantExpression d C Γ i j) :=
  ⟨⟨rfl,original_live_lower_match p D hD F regP j⟩,
    ⟨FixedCorrectionKernel.const_registers (-1) d Y O,
      matches_finSum d Y O 4 _ _ (fun k=>
        ⟨regP.commonMatrix hD F (.gamma k i j),original_live_lower_match p D hD F regP k⟩)⟩⟩

private theorem original_live_residual_match (i : Fin 9) :
    fit (commonOriginalMetricResidualLayout p D hD F i) (actualMetricResidualExpression d C Γ i) :=
  ⟨rfl,⟨FixedCorrectionKernel.const_registers (-1) d Y O,
    ⟨original_live_cov_match p D hD F regP _ _,original_live_cov_match p D hD F regP _ _⟩⟩⟩

theorem original_live_actual_metric_correction_fixed_layout (ell : Tangent→L[ℝ]ℝ) :
    fit (commonOriginalMetricScalarLayout p D hD F ell)
      (actualMetricScalarLiftExpression p.κ (movingProfileLab p X) (movingProfileU p X)
        (movingProfileInv p X) d (nativeCorrectionProjectedProfile p X d R) C ell) := by
  refine ⟨?_,?_⟩
  · exact matches_finSum d Y O 4 _ _ (fun j=>⟨regP.commonDirection hD F ell (.inl j),
      matches_finSum d Y O 4 _ _ (fun k=>
        ⟨regP.commonMatrix hD F (.gramInv j k),original_live_lower_match p D hD F regP k⟩)⟩)
  · exact matches_finSum d Y O 9 _ _ (fun j=>⟨regP.commonDirection hD F ell (.inr j),
      matches_finSum d Y O 9 _ _ (fun k=>
        ⟨regP.commonMatrix hD F (.normalInv j k),original_live_residual_match p D hD F regP k⟩)⟩)

def commonOriginalDecodedMetricLayout
    (E : Set MovingInput) (hE : IsOpen E)
    (Q : ∀ q∈E,AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (i : Fin 13) : OriginalMetricLayout :=
  FixedCorrectionLayout.finSum 13 fun j=>
    .scale 0 ((originalNativeFixedDecoder p E hE Q i j).rebase
      (ContinuousLinearMap.fst ℝ MovingInput CorrectionBackgroundProfile))
      (commonOriginalMetricScalarLayout p D hD F (actualTameNativeReading j))

theorem original_live_actual_decoded_correction_fixed_layout
    (E : Set MovingInput) (hE : IsOpen E)
    (Q : ∀ q∈E,AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (reg : MapsTo X O (originalNativeDecoderSafe p E)) (i : Fin 13) :
    fit (commonOriginalDecodedMetricLayout p D hD F E hE Q i)
      (actualMovingRegisteredDecodedMetricExpression p X d (nativeCorrectionProjectedProfile p X d R) i) := by
  have yD : ContDiffOn ℝ ∞ Y O := regP.X_smooth.prodMk regP.R_smooth
  unfold commonOriginalDecodedMetricLayout actualMovingRegisteredDecodedMetricExpression
  apply matches_finSum
  intro j
  refine ⟨?_,original_live_actual_metric_correction_fixed_layout p D hD F regP (actualTameNativeReading j)⟩
  exact (originalNativeFixedDecoder p E hE Q i j).rebase_registers
    (ContinuousLinearMap.fst ℝ MovingInput CorrectionBackgroundProfile) regP.open_source yD
    (original_native_fixed_decoder_literal p E hE Q i j (d:=d) reg)

#print axioms original_live_actual_metric_correction_fixed_layout
#print axioms original_live_actual_decoded_correction_fixed_layout
end SAQG.Sections.Gravity.MaterialGramConnection
