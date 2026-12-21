import Gravity.Section09HamiltonPackedCarrier
import Gravity.Section09ActualCorrectionFullSeam

/-! The actual existing finite coefficient kernels are transported to
the fixed-base angular gauge of the real periodic carrier. The base
angle is an independent jet slot, not the angular output of X. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set
open scoped ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9.RingMask
open FixedCorrectionKernel

abbrev FixedBaseCorrectionProfile :=
  ℝ×(MovingInput×(MovingInput×CorrectionBackgroundProfile))

def rebuildFixedBaseCorrectionProfile (a : FixedBaseCorrectionProfile) : CorrectionProfileBase :=
  (a.2.1 + (a.2.2.1.1,originalRotateRegisteredOffsets (-a.1) a.2.2.1.2),a.2.2.2)

theorem original_fixed_base_correction_profile_smooth :
    ContDiff ℝ ∞ rebuildFixedBaseCorrectionProfile := by
  have H := original_registered_slots_rotation_smooth.comp
    ((contDiff_fst.neg : ContDiff ℝ ∞ (fun a : FixedBaseCorrectionProfile=>-a.1)).prodMk
      (contDiff_snd.snd.fst.snd))
  exact (contDiff_snd.fst.add (contDiff_snd.snd.fst.fst.prodMk H)).prodMk contDiff_snd.snd.snd

theorem original_fixed_base_coefficient_profile_readback
    (x : TorusCover) (base : MovingInput) (w : HamiltonCoord→ℝ) (R : CorrectionBackgroundProfile) :
    rebuildFixedBaseCorrectionProfile (packedMaterialAngle x,base,hDecode w,R)=
      (base+unpackMaterialTangent x w,R) := rfl

def fixedBaseProfileKernel {r : ℕ} (K : FixedCorrectionKernel CorrectionProfileBase r) :
    FixedCorrectionKernel FixedBaseCorrectionProfile r :=
  K.throughChart rebuildFixedBaseCorrectionProfile univ isOpen_univ
    original_fixed_base_correction_profile_smooth.contDiffOn

theorem original_actual_fixed_base_profile_kernel_registers
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {r : ℕ}
    (K : FixedCorrectionKernel CorrectionProfileBase r)
    (d : Fin 4→H) (chart : H→TorusCover) (b : H→MovingInput)
    (w : H→HamiltonCoord→ℝ) (R : H→CorrectionBackgroundProfile)
    {O : Set H} {f : H→ℝ} (openO : IsOpen O)
    (packedSmooth : ContDiffOn ℝ ∞
      (fun q=>(packedMaterialAngle (chart q),b q,hDecode (w q),R q)) O)
    (actual : K.Registers d (fun q=>(b q+unpackMaterialTangent (chart q) (w q),R q)) O f) :
    (fixedBaseProfileKernel K).Registers d
      (fun q=>(packedMaterialAngle (chart q),b q,hDecode (w q),R q)) O f :=
  K.throughChart_registers rebuildFixedBaseCorrectionProfile isOpen_univ
    original_fixed_base_correction_profile_smooth.contDiffOn openO packedSmooth
    (fun _ _=>mem_univ _) (fun q _=>(original_fixed_base_coefficient_profile_readback (chart q) (b q) (w q) (R q)).symm) actual

#print axioms original_fixed_base_correction_profile_smooth
#print axioms original_actual_fixed_base_profile_kernel_registers
end SAQG.Sections.Gravity.Hamilton09

