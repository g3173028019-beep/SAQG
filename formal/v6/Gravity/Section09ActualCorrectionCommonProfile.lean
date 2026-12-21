import Gravity.Section09ActualCorrectionCommonDensity

/-! One finite-dimensional, state-independent readout for the actual
moving cofactor system. All fields come from the same immersion and its
carried reference normals; changing the immersion does not choose a new
outer denominator law. -/
noncomputable section
open Set Matrix Filter
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 900
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] Matrix.det movingLaboratory movingU movingInv nativeCorrectionSlotsOuter
  profileOuterGram profileOuterNine correctionProfileCOuter actualMaterialGramArray
  actualMaterialNineNormalMatrix actualMaterialMissingArray

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {p : ChartParameters} {X : H→MovingInput} {R : H→CorrectionBackgroundProfile}
  {d : Fin 4→H} {O : Set H} {D : Set MovingInput}
local notation "Y" => (fun x=>(X x,R x))
def commonNativeProfileCurl (p : ChartParameters) (D : Set MovingInput) (hD : IsOpen D)
    (F : SmoothPhysicalProfileChart p D) (i : Fin 3) : FixedProfileKernel 4 :=
  let T := original_profile_curl_ratio_regular_open_and_smooth p D hD F i
  ⟨fun a=>correctionProfileCurlRatioOuter p a i,profileOpenRatio p D,T.1,T.2⟩

theorem ActualMovingProfileRegion.commonCurl (A : ActualMovingProfileRegion p X R d O D)
    (hD : IsOpen D) (F : SmoothPhysicalProfileChart p D) (i : Fin 3) :
    (commonNativeProfileCurl p D hD F i).Registers d Y O
      (actualMetricCurlRatio d (movingProfileC p X R d) (movingProfileΓ p X d) i) := by
  let Ω := movingProfileΩ p X R d
  have J := A.commonCore F
  have J₃ : MapsTo (actualCorrectionDirectionalJet d 3 Y) O (profileOpenOmega p D) := by
    intro q hq
    change correctionJetValue (actualCorrectionDirectionalJet d 3 Y q)∈profileOpenC p D
    rw [original_actual_directional_jet_value]
    exact J hq
  have J₄ : MapsTo (actualCorrectionDirectionalJet d 4 Y) O (profileOpenCurl p D) := by
    intro q hq
    change correctionJetValue (actualCorrectionDirectionalJet d 4 Y q)∈profileOpenOmega p D
    rw [original_actual_directional_jet_value]
    exact J₃ hq
  have S (q : H) ( hq : q∈O) (j : Fin 4) :
      DifferentiableAt ℝ (fun z=>correctionProfileDensityOuter p z j)
        (actualCorrectionDirectionalJet d 3 Y q) :=
    (original_profile_Omega_regular_smooth p D F _ (J₃ hq) j).differentiableAt (by simp)
  have hdq (q : H) (hq : q∈O) :=
    original_correction_profile_denominator_from_literal_density p Y d A.open_source
      (A.X_smooth.prodMk A.R_smooth) hq Ω (A.commonDensity F) (S q hq)
  have hcq (q : H) (hq : q∈O) :=
    original_correction_profile_curl_from_literal_density p Y d A.open_source
      (A.X_smooth.prodMk A.R_smooth) hq i Ω (A.commonDensity F) (S q hq)
  refine ⟨?_,?_⟩
  · intro q hq
    refine ⟨J₄ hq,?_⟩
    change correctionProfileCurlDenOuter p (actualCorrectionDirectionalJet d 4 Y q)≠0
    rw [hdq q hq]
    exact A.curl_regular q hq
  · intro q hq
    exact (congrArg₂ (·/·) (hcq q hq) (hdq q hq)).symm

def commonNativeProfileDensity (p : ChartParameters) (D : Set MovingInput) (hD : IsOpen D)
    (F : SmoothPhysicalProfileChart p D) (i : Fin 4) : FixedProfileKernel 3 :=
  ⟨fun u=>correctionProfileDensityOuter p u i,profileOpenOmega p D,
    (original_profile_actual_regular_domains_open p D hD F).2.2.preimage
      (correction_jet_value_smooth (E:=CorrectionProfileBase) 2).continuous,
    fun u hu=>(original_profile_Omega_regular_smooth p D F u hu i).contDiffWithinAt⟩

theorem ActualMovingProfileRegion.commonOmega (A : ActualMovingProfileRegion p X R d O D)
    (hD : IsOpen D) (F : SmoothPhysicalProfileChart p D) (i : Fin 4) :
    (commonNativeProfileDensity p D hD F i).Registers d Y O (fun q=>movingProfileΩ p X R d q i) := by
  refine ⟨?_,A.commonDensity F i⟩
  intro q hq
  change correctionJetValue (actualCorrectionDirectionalJet d 3 Y q)∈profileOpenC p D
  rw [original_actual_directional_jet_value]
  exact A.commonCore F hq

#print axioms ActualMovingProfileRegion.commonCurl
#print axioms ActualMovingProfileRegion.commonOmega
end SAQG.Sections.Gravity.MaterialGramConnection
