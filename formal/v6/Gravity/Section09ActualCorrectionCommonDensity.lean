import Gravity.Section09ActualCorrectionCommonProfileCore

noncomputable section
open Set
open scoped ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] correctionProfileDensityOuter actualMaterialDensityOmega actualMaterialRaisedSymbols
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {p : ChartParameters} {X : H→MovingInput} {R : H→CorrectionBackgroundProfile}
  {d : Fin 4→H} {O : Set H} {D : Set MovingInput}
local notation "Y" => (fun x=>(X x,R x))

theorem original_literal_profile_density_eqOn
    (p : ChartParameters) (X : H→MovingInput) (R : H→CorrectionBackgroundProfile)
    (d : Fin 4→H) {O : Set H} (hO : IsOpen O)
    (sX : ContDiffOn ℝ ∞ X O) (sR : ContDiffOn ℝ ∞ R O)
    (F : ∀ q∈O,MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X q))
    (i : Fin 4) :
    let lab := movingLaboratory p ∘ X
    let U := movingU p ∘ X
    let Ui := movingInv p ∘ X
    let N := nativeCorrectionProjectedProfile p X d R
    let C := fun q=>actualMaterialMissingArray p.κ lab U Ui q d (N q)
    let Γ := actualMaterialRaisedSymbols p.κ lab U Ui d
    (∀ q∈O,(actualMaterialGramArray p.κ lab U Ui d q).det≠0) →
    (∀ q∈O,(actualMaterialNineNormalMatrix p.κ lab U Ui q d (N q)).det≠0) →
    EqOn (fun x=>actualMaterialDensityOmega d C Γ x i)
      (fun q=>correctionProfileDensityOuter p (actualCorrectionDirectionalJet d 3 (fun x=>(X x,R x)) q) i) O := by
  intro lab U Ui N C Γ hg hm q hq
  exact (original_actual_correction_profile_density_exact p X R d hO sX sR F hq i (hg q hq) (hm q hq)).symm

theorem ActualMovingProfileRegion.commonDensity (A : ActualMovingProfileRegion p X R d O D)
    (F : SmoothPhysicalProfileChart p D) (i : Fin 4) :
    EqOn (fun x=>movingProfileΩ p X R d x i)
      ((fun u=>correctionProfileDensityOuter p u i) ∘ actualCorrectionDirectionalJet d 3 Y) O := by
  exact original_literal_profile_density_eqOn p X R d A.open_source A.X_smooth A.R_smooth
    (fun x hx=>F (X x) (A.image_inside hx)) i A.G_regular A.M_regular

#print axioms original_literal_profile_density_eqOn
#print axioms ActualMovingProfileRegion.commonDensity
end SAQG.Sections.Gravity.MaterialGramConnection
