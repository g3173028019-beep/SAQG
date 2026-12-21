import Gravity.Section09ActualCorrectionFixedKernel
import Gravity.Section09ActualCorrectionProfileCoreRegister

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
  profileOuterGram profileOuterNine correctionProfileCOuter actualMaterialDensityOmega
  correctionProfileDensityOuter actualMaterialRaisedSymbols actualMaterialGramArray
  actualMaterialNineNormalMatrix actualMaterialMissingArray

abbrev FixedProfileKernel (r : ℕ) := FixedCorrectionKernel CorrectionProfileBase r

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def movingProfileLab (p : ChartParameters) (X : H→MovingInput) := movingLaboratory p ∘ X
def movingProfileU (p : ChartParameters) (X : H→MovingInput) := movingU p ∘ X
def movingProfileInv (p : ChartParameters) (X : H→MovingInput) := movingInv p ∘ X
def movingProfileC (p : ChartParameters) (X : H→MovingInput) (R : H→CorrectionBackgroundProfile)
    (d : Fin 4→H) (q : H) :=
  actualMaterialMissingArray p.κ (movingProfileLab p X) (movingProfileU p X) (movingProfileInv p X)
    q d (nativeCorrectionProjectedProfile p X d R q)
def movingProfileΓ (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H) :=
  actualMaterialRaisedSymbols p.κ (movingProfileLab p X) (movingProfileU p X) (movingProfileInv p X) d
def movingProfileΩ (p : ChartParameters) (X : H→MovingInput) (R : H→CorrectionBackgroundProfile)
    (d : Fin 4→H) :=
  actualMaterialDensityOmega d (movingProfileC p X R d) (movingProfileΓ p X d)

structure ActualMovingProfileRegion (p : ChartParameters) (X : H→MovingInput)
    (R : H→CorrectionBackgroundProfile) (d : Fin 4→H) (O : Set H) (D : Set MovingInput) : Prop where
  open_source : IsOpen O
  X_smooth : ContDiffOn ℝ ∞ X O
  R_smooth : ContDiffOn ℝ ∞ R O
  image_inside : MapsTo X O D
  G_regular : ∀ q∈O,(actualMaterialGramArray p.κ (movingProfileLab p X) (movingProfileU p X)
    (movingProfileInv p X) d q).det≠0
  M_regular : ∀ q∈O,(actualMaterialNineNormalMatrix p.κ (movingProfileLab p X) (movingProfileU p X)
    (movingProfileInv p X) q d (nativeCorrectionProjectedProfile p X d R q)).det≠0
  C_regular : ∀ q∈O,(movingProfileC p X R d q).det≠0
  curl_regular : ∀ q∈O,materialCurlSquare (d 0) (fun j=>d j.succ)
    (fun x=>movingProfileΩ p X R d x 0) (fun j x=>movingProfileΩ p X R d x j.succ) q≠0

variable {p : ChartParameters} {X : H→MovingInput} {R : H→CorrectionBackgroundProfile}
  {d : Fin 4→H} {O : Set H} {D : Set MovingInput}
abbrev SmoothPhysicalProfileChart (p : ChartParameters) (D : Set MovingInput) :=
  ∀ q∈D,MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) q
local notation "Y" => (fun x=>(X x,R x))

theorem ActualMovingProfileRegion.commonCore (A : ActualMovingProfileRegion p X R d O D)
    (F : SmoothPhysicalProfileChart p D) : MapsTo (actualCorrectionDirectionalJet d 2 Y) O (profileOpenC p D) := by
  intro q hq
  let a := actualCorrectionDirectionalJet d 2 Y q
  obtain ⟨E,G,M,C⟩ := original_actual_profile_jet_core_readback p X R d A.open_source A.X_smooth
    A.R_smooth (fun x hx=>F (X x) (A.image_inside hx)) hq
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · change profileTargetBase a∈D
    rw [E]
    exact A.image_inside hq
  · change (profileOuterGram p a).det≠0
    rw [G]
    exact A.G_regular q hq
  · change (profileOuterNine p a).det≠0
    rw [M]
    exact A.M_regular q hq
  · change (correctionProfileCOuter p a).det≠0
    rw [C]
    exact A.C_regular q hq

#print axioms ActualMovingProfileRegion.commonCore
end SAQG.Sections.Gravity.MaterialGramConnection
