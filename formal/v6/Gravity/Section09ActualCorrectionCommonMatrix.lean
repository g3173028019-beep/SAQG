import Gravity.Section09ActualCorrectionCommonProfileCore

/-! Actual inverse Gram, normal inverse, trace coefficients, Kelvin
cofactor and Koszul entries on the same open current-profile jet. -/
noncomputable section
open Set Matrix
open scoped ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] Matrix.det movingLaboratory movingU movingInv nativeCorrectionSlotsOuter
  actualMaterialGramArray actualMaterialNineNormalMatrix actualMaterialMissingArray
  profileOuterGram profileOuterNine correctionProfileCOuter

inductive NativeProfileMatrixSlot where
  | gramInv : Fin 4→Fin 4→NativeProfileMatrixSlot
  | normalInv : Fin 9→Fin 9→NativeProfileMatrixSlot
  | missing : Fin 4→Fin 4→NativeProfileMatrixSlot
  | missingInv : Fin 4→Fin 4→NativeProfileMatrixSlot
  | gamma : Fin 4→Fin 4→Fin 4→NativeProfileMatrixSlot

def nativeProfileMatrixReadout (p : ChartParameters) :
    NativeProfileMatrixSlot→ProfileJet2→ℝ
  | .gramInv i j,a => (profileOuterGram p a)⁻¹ i j
  | .normalInv i j,a => (profileOuterNine p a)⁻¹ i j
  | .missing i j,a => correctionProfileCOuter p a i j
  | .missingInv i j,a => (correctionProfileCOuter p a)⁻¹ i j
  | .gamma k i j,a => correctionProfileGammaOuter p a k i j

theorem original_native_profile_matrix_readout_smooth (p : ChartParameters)
    (D : Set MovingInput) (F : SmoothPhysicalProfileChart p D) (i : NativeProfileMatrixSlot) :
    ContDiffOn ℝ ∞ (nativeProfileMatrixReadout p i) (profileOpenC p D) := by
  have H a b c e k := original_profile_metric_coefficients_smooth_on_regular p D F a b c e k
  cases i with
  | gramInv i j => exact (H i j 0 0 0).1.mono (fun _ ha=>ha.1.1)
  | normalInv i j => exact (H 0 0 i j 0).2.1.mono (fun _ ha=>ha.1)
  | missing i j => exact (H i j 0 0 0).2.2.1.mono (fun _ ha=>ha.1)
  | missingInv i j => exact (H i j 0 0 0).2.2.2.1
  | gamma k i j => exact (H i j 0 0 k).2.2.2.2.mono (fun _ ha=>ha.1.1)

def commonNativeProfileMatrix (p : ChartParameters) (D : Set MovingInput) (hD : IsOpen D)
    (F : SmoothPhysicalProfileChart p D) (i : NativeProfileMatrixSlot) : FixedProfileKernel 2 :=
  ⟨nativeProfileMatrixReadout p i,profileOpenC p D,
    (original_profile_actual_regular_domains_open p D hD F).2.2,
    original_native_profile_matrix_readout_smooth p D F i⟩

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
def physicalNativeProfileMatrixReadout (p : ChartParameters) (X : H→MovingInput)
    (R : H→CorrectionBackgroundProfile) (d : Fin 4→H) :
    NativeProfileMatrixSlot→H→ℝ
  | .gramInv i j,q => (actualMaterialGramArray p.κ (movingProfileLab p X) (movingProfileU p X)
      (movingProfileInv p X) d q)⁻¹ i j
  | .normalInv i j,q => (actualMaterialNineNormalMatrix p.κ (movingProfileLab p X)
      (movingProfileU p X) (movingProfileInv p X) q d (nativeCorrectionProjectedProfile p X d R q))⁻¹ i j
  | .missing i j,q => movingProfileC p X R d q i j
  | .missingInv i j,q => (movingProfileC p X R d q)⁻¹ i j
  | .gamma k i j,q => movingProfileΓ p X d q k i j

theorem original_native_profile_matrix_exact_from_literal_parts
    (p : ChartParameters) (X : H→MovingInput) (R : H→CorrectionBackgroundProfile)
    (d : Fin 4→H) (q : H) (J : ProfileJet2)
    (G : profileOuterGram p J=actualMaterialGramArray p.κ (movingProfileLab p X)
      (movingProfileU p X) (movingProfileInv p X) d q)
    (M : profileOuterNine p J=actualMaterialNineNormalMatrix p.κ (movingProfileLab p X)
      (movingProfileU p X) (movingProfileInv p X) q d (nativeCorrectionProjectedProfile p X d R q))
    (C : correctionProfileCOuter p J=movingProfileC p X R d q)
    (Γ : ∀ k i j, correctionProfileGammaOuter p J k i j=movingProfileΓ p X d q k i j)
    (a : NativeProfileMatrixSlot) :
    physicalNativeProfileMatrixReadout p X R d a q=nativeProfileMatrixReadout p a J := by
  cases a with
  | gramInv i j => exact congrArg (fun v : MaterialSmallMatrix=>v⁻¹ i j) G.symm
  | normalInv i j => exact congrArg (fun v : Matrix (Fin 9) (Fin 9) ℝ=>v⁻¹ i j) M.symm
  | missing i j => exact congrArg (fun v : MaterialSmallMatrix=>v i j) C.symm
  | missingInv i j => exact congrArg (fun v : MaterialSmallMatrix=>v⁻¹ i j) C.symm
  | gamma k i j => exact (Γ k i j).symm

theorem ActualMovingProfileRegion.commonGamma_literal
    {p : ChartParameters} {X : H→MovingInput} {R : H→CorrectionBackgroundProfile}
    {d : Fin 4→H} {O : Set H} {D : Set MovingInput}
    (A : ActualMovingProfileRegion p X R d O D)
    (F : SmoothPhysicalProfileChart p D) {q : H} (hq : q∈O) (k i j : Fin 4) :
    correctionProfileGammaOuter p (actualCorrectionDirectionalJet d 2 (fun q=>(X q,R q)) q)
      k i j=movingProfileΓ p X d q k i j := by
  change nativeCorrectionGammaOuter p
    (correctionProfileXJet (actualCorrectionDirectionalJet d 2 (fun q=>(X q,R q)) q)) k i j=_
  have XJ : correctionProfileXJet (actualCorrectionDirectionalJet d 2 (fun q=>(X q,R q)) q)=
      actualCorrectionDirectionalJet d 2 X q :=
    (original_actual_background_profile_is_same_jet d X R 2 A.open_source A.X_smooth A.R_smooth hq).1
  rw [XJ]
  exact original_native_correction_gamma_outer_exact p X d A.open_source
    A.X_smooth (fun x hx=>F (X x) (A.image_inside hx)) hq k i j

theorem ActualMovingProfileRegion.commonMatrix
    {p : ChartParameters} {X : H→MovingInput} {R : H→CorrectionBackgroundProfile}
    {d : Fin 4→H} {O : Set H} {D : Set MovingInput}
    (A : ActualMovingProfileRegion p X R d O D) (hD : IsOpen D)
    (F : SmoothPhysicalProfileChart p D) (a : NativeProfileMatrixSlot) :
    (commonNativeProfileMatrix p D hD F a).Registers d (fun q=>(X q,R q)) O
      (physicalNativeProfileMatrixReadout p X R d a) := by
  refine ⟨A.commonCore F,?_⟩
  intro q hq
  obtain ⟨_,G,M,C⟩ := original_actual_profile_jet_core_readback p X R d
    A.open_source A.X_smooth A.R_smooth (fun x hx=>F (X x) (A.image_inside hx)) hq
  exact original_native_profile_matrix_exact_from_literal_parts p X R d q _ G M C
    (A.commonGamma_literal F hq) a

#print axioms original_native_profile_matrix_exact_from_literal_parts
#print axioms ActualMovingProfileRegion.commonGamma_literal
#print axioms original_native_profile_matrix_readout_smooth
#print axioms ActualMovingProfileRegion.commonMatrix
end SAQG.Sections.Gravity.MaterialGramConnection
