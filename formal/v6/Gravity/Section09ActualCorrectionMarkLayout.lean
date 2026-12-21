import Gravity.Section09ActualCorrectionMetricLayout
import Gravity.Section09ActualCorrectionCommonMark
import Gravity.Section09ActualCorrectionRegisteredForward

/-! The source's undriven mark and P/Q correction use the same decoded
physical metric layout. The mark never reads a different realization
of the current immersion. -/
noncomputable section
open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open FixedCorrectionLayout

variable (p : ChartParameters) (D : Set MovingInput) (hD : IsOpen D) (F : SmoothPhysicalProfileChart p D)
variable (E : Set MovingInput) (hE : IsOpen E)
variable (Q : ∀ q∈E,AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
variable (B : Set (MovingInput×MovingInput)) (hB : IsOpen B)
variable (M : ContDiffOn ℝ ∞ (movingActualMark p) B)

local notation "projX" => (ContinuousLinearMap.fst ℝ MovingInput CorrectionBackgroundProfile)
local notation "dec" => commonOriginalDecodedMetricLayout p D hD F E hE Q
local notation "mk" => commonNativeMarkCovector p B hB M

def commonOriginalMarkLayout : OriginalMetricLayout :=
  .add (FixedCorrectionLayout.finSum 13 fun i=>.scale 1 ((mk false (actualTameMarkBasis i)).rebase projX) (dec i))
    (FixedCorrectionLayout.finSum 13 fun i=>.scale 1 ((mk true (actualTameMarkBasis i)).rebase projX) (.diff 3 (dec i)))

def commonOriginalMarkResidualLayout :
    FixedCorrectionLayout CorrectionProfileBase (Option (Fin 4×Fin 4)) :=
  .add (.slot none) (.scale 0 (FixedCorrectionKernel.const (-1))
    (FixedCorrectionLayout.relabel some (commonOriginalMarkLayout p D hD F E hE Q B hB M)))

def commonOriginalAxialLayout (i : Fin 4) :
    FixedCorrectionLayout CorrectionProfileBase (Option (Fin 4×Fin 4)) :=
  .scale 2 ((commonNativeMarkAxial p B hB M i).rebase projX)
    (commonOriginalMarkResidualLayout p D hD F E hE Q B hB M)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {X : H→MovingInput} {R : H→CorrectionBackgroundProfile} {d : Fin 4→H} {O : Set H}
variable (regP : ActualMovingProfileRegion p X R d O D)
variable (decReg : MapsTo X O (originalNativeDecoderSafe p E))
variable (markReg : MapsTo (actualMovingMarkJet X (d 3)) O B)
include regP decReg markReg
local notation "Y" => (fun q=>(X q,R q))
local notation "N" => nativeCorrectionProjectedProfile p X d R
local notation "fit" => Matches d Y O

theorem original_live_actual_mark_fixed_layout :
    fit (commonOriginalMarkLayout p D hD F E hE Q B hB M)
      (actualMovingRegisteredMarkReadoutExpression p X d N) := by
  have D' := original_live_actual_decoded_correction_fixed_layout p D hD F regP E hE Q decReg
  have sY : ContDiffOn ℝ ∞ Y O := regP.X_smooth.prodMk regP.R_smooth
  have K (i : Fin 13) (b : Bool) : ((mk b (actualTameMarkBasis i)).rebase projX).Registers d Y O
      (fun q=>if b then actualMovingMarkP p X (d 3) q (actualTameMarkBasis i)
        else actualMovingMarkS p X (d 3) q (actualTameMarkBasis i)) :=
    (mk b (actualTameMarkBasis i)).rebase_registers projX regP.open_source sY
      (original_common_native_mark_covector_readback p X d hB M markReg b (actualTameMarkBasis i))
  exact ⟨matches_finSum d Y O 13 _ _ (fun i=>⟨K i false,D' i⟩),
    matches_finSum d Y O 13 _ _ (fun i=>⟨K i true,⟨rfl,D' i⟩⟩)⟩

theorem original_live_actual_mark_residual_fixed_layout :
    fit (commonOriginalMarkResidualLayout p D hD F E hE Q B hB M)
      (actualMovingRegisteredCorrectionResidualExpression p X d N) :=
  ⟨rfl,⟨FixedCorrectionKernel.const_registers (-1) d Y O,
    matches_relabel d Y O some (original_live_actual_mark_fixed_layout
      p D hD F E hE Q B hB M regP decReg markReg)⟩⟩

theorem original_live_actual_axial_fixed_layout (rank : ∀ q∈O,actualMovingMarkAxialDet p X d q≠0)
    (i : Fin 4) :
    fit (commonOriginalAxialLayout p D hD F E hE Q B hB M i)
      (actualMovingRegisteredCorrectionAxialExpression p X d N (fun _=>1) i) := by
  have sY : ContDiffOn ℝ ∞ Y O := regP.X_smooth.prodMk regP.R_smooth
  have regP' := (commonNativeMarkAxial p B hB M i).rebase_registers projX regP.open_source sY
    (original_common_native_mark_axial_readback p X d regP.open_source hB regP.X_smooth M markReg rank i)
  have eq : (fun q=>1 * actualMovingMarkAxialFactor p X d q i)=
      (fun q=>actualMovingMarkAxialFactor p X d q i) := by funext q; simp
  have regP'' := eq.symm ▸ regP'
  have hM := original_live_actual_mark_fixed_layout p D hD F E hE Q B hB M regP decReg markReg
  exact ⟨regP'',⟨rfl,⟨FixedCorrectionKernel.const_registers (-1) d Y O,
    matches_relabel d Y O some hM⟩⟩⟩

#print axioms original_live_actual_mark_fixed_layout
#print axioms original_live_actual_axial_fixed_layout
end SAQG.Sections.Gravity.MaterialGramConnection
