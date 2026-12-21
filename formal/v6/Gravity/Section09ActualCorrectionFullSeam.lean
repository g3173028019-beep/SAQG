import Gravity.Section09ActualCorrectionChartJet
import Gravity.Section09ActualCorrectionRegisteredConjugation
import Gravity.Section09ActualCorrectionProfileCofactor

/-! Exact full-moving-state endpoint: retain the four coordinate-motion
entries so the correction and forward rows share their literal X and
mark. The actual thirteen material slots use the prescribed seam
trivialization. No re-encoding of the mark is presumed. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.Smooth9.RingMask

def originalRebuildFullSeamedProfile (a : CorrectionProfileBase) : CorrectionProfileBase :=
  ((a.1.1,originalRotateRegisteredOffsets (-cy a.1) a.1.2),a.2)

theorem original_rebuild_full_seamed_profile_smooth :
    ContDiff ℝ ∞ originalRebuildFullSeamedProfile := by
  have cyS : ContDiff ℝ ∞ (fun a : CorrectionProfileBase=>cy a.1) := by
    unfold cy
    exact contDiff_fst.fst.snd.snd.snd
  have M : ContDiff ℝ ∞ (fun a : CorrectionProfileBase=>(-cy a.1,a.1.2)) :=
    cyS.neg.prodMk contDiff_fst.snd
  exact (contDiff_fst.fst.prodMk (original_registered_slots_rotation_smooth.comp M)).prodMk
    contDiff_snd

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_full_moving_registered_profile_readback
    (X : H→MovingInput) (u : H→FieldOffsets) (R : H→CorrectionBackgroundProfile)
    {O : Set H} (same : EqOn u (fun q=>originalRotateRegisteredOffsets (cy (X q)) (X q).2) O) :
    EqOn (fun q=>(X q,R q)) (originalRebuildFullSeamedProfile ∘ (fun q=>(((X q).1,u q),R q))) O := by
  intro q hq
  change (X q,R q)=(((X q).1,originalRotateRegisteredOffsets (-cy (X q)) (u q)),R q)
  rw [same hq,original_registered_slots_rotation_inverse]

def fullSeamedProfileKernel {r : ℕ} (K : FixedCorrectionKernel CorrectionProfileBase r) :
    FixedCorrectionKernel CorrectionProfileBase r :=
  K.throughChart originalRebuildFullSeamedProfile univ isOpen_univ
    original_rebuild_full_seamed_profile_smooth.contDiffOn

theorem original_full_moving_registered_coefficient_readback
    {r : ℕ} (K : FixedCorrectionKernel CorrectionProfileBase r)
    (X : H→MovingInput) (u : H→FieldOffsets) (R : H→CorrectionBackgroundProfile)
    (d : Fin 4→H) (f : H→ℝ) {O : Set H} (hO : IsOpen O)
    (sX : ContDiffOn ℝ ∞ X O) (su : ContDiffOn ℝ ∞ u O) (sR : ContDiffOn ℝ ∞ R O)
    (same : EqOn u (fun q=>originalRotateRegisteredOffsets (cy (X q)) (X q).2) O)
    (actual : K.Registers d (fun q=>(X q,R q)) O f) :
    (fullSeamedProfileKernel K).Registers d (fun q=>(((X q).1,u q),R q)) O f :=
  K.throughChart_registers originalRebuildFullSeamedProfile isOpen_univ
    original_rebuild_full_seamed_profile_smooth.contDiffOn hO ((sX.fst.prodMk su).prodMk sR)
    (fun _ _=>mem_univ _) (original_full_moving_registered_profile_readback X u R same) actual

#print axioms original_full_moving_registered_profile_readback
#print axioms original_full_moving_registered_coefficient_readback
end SAQG.Sections.Gravity.MaterialGramConnection
