import Gravity.MaterialCKCovariantDriveDerivative
import Mathlib.Analysis.Normed.Operator.Asymptotics

/-! At δ=0, the temporal launch varies the velocity, not the initial
point. Consequently the actual decoded laboratory/body velocity map
is a single bounded linear map on this comparison and transports the
proved offset derivative and its second-order remainder exactly. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialGramProjection
open Matrix Filter Asymptotics
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 850000
attribute [local irreducible] solvedCovariantCK analyticCKMatrix movingLaboratory movingU movingInv movingActualMark

theorem original_actual_physical_drive_derivative_at_fixed_initial_point
    (c : ChartParameters) (p : Reference) {j : ℝ→LowerCKJet}
    (g : ℝ→CKForcing) (n : ℕ) (ζ y : ℝ) (hj : AnalyticCKJetAt j 0)
    (hF : AnalyticFieldAt (movingLaboratory c) (movingU c) (movingInv c) (j 0).point)
    (hM : AnalyticAt ℝ (movingActualMark c) ((j 0).point,(j 0).spatialRate 2))
    (hd : (analyticCKMatrix c (j 0) (quietPhysicalSeed p 2 y)).det ≠ 0)
    (same : ∀ᶠ ε in 𝓝 (0:ℝ), (j ε).point=(j 0).point) :
    let Δ := fun ε => solvedPhysicalTemporalAcceleration c (j ε) (sourceTemporalHarmonicForcing c p n ε ζ y (g ε))
        (quietPhysicalSeed p 2 y) - solvedPhysicalTemporalAcceleration c (j ε) (g ε) (quietPhysicalSeed p 2 y)
    let A := offsetTangentLinear c (j 0).point ((analyticCKMatrix c (j 0) (quietPhysicalSeed p 2 y))⁻¹
      *ᵥ actualUnitDriveReadout c p n ζ y)
    HasDerivAt Δ A 0 ∧ (fun ε => Δ ε-ε • A) =O[𝓝 (0:ℝ)] (fun ε=>ε^2) := by
  intro Δ A
  let f := fun ε : ℝ => solvedCovariantCK c (j ε)
    (sourceTemporalHarmonicForcing c p n ε ζ y (g ε)) (quietPhysicalSeed p 2 y) -
    solvedCovariantCK c (j ε) (g ε) (quietPhysicalSeed p 2 y)
  let a := ((analyticCKMatrix c (j 0) (quietPhysicalSeed p 2 y))⁻¹ *ᵥ actualUnitDriveReadout c p n ζ y)
  let L := (offsetTangentLinear c (j 0).point).toContinuousLinearMap
  have E : Δ =ᶠ[𝓝 (0:ℝ)] fun ε=>L (f ε) := by
    filter_upwards [same] with ε he
    unfold Δ solvedPhysicalTemporalAcceleration
    rw [←map_sub,he]
    rfl
  have H := original_actual_covariant_moving_drive_derivative_and_quadratic c p g n ζ y hj hF hM hd
  have hdA : HasDerivAt f a 0 := H.1
  have T := (L.hasFDerivAt.comp 0 hdA.hasFDerivAt).hasDerivAt
  change HasDerivAt (fun ε=>L (f ε)) (L ((ContinuousLinearMap.toSpanSingleton ℝ a) 1)) 0 at T
  have U : HasDerivAt (fun ε=>L (f ε)) A 0 := by
    change HasDerivAt (fun ε=>L (f ε)) (L a) 0
    simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul] using T
  refine ⟨U.congr_of_eventuallyEq E,?_⟩
  have H₂ : (fun ε=>f ε-ε • a) =O[𝓝 (0:ℝ)] (fun ε=>ε^2) := H.2
  refine ((L.isBigO_comp _ _).trans H₂).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [E] with ε he
  change L (f ε-ε • a)=Δ ε-ε • L a
  rw [map_sub,map_smul,he]

#print axioms original_actual_physical_drive_derivative_at_fixed_initial_point
end
end SAQG.Sections.Gravity.MaterialGramConnection
