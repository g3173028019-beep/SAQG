import Gravity.MaterialGramFieldChart
import Gravity.MaterialRaisedAcceleration

/-! The same corrected coordinate acceleration feeds the literal mark
and the actual ambient Gram system, precisely when the chart differential
lifts the actual ambient connection correction. This is the type of the
remaining chart-frame equation, not an assumed Taylor family. -/

open Filter Set
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 850000
set_option linter.constructorNameAsVariable false

attribute [local irreducible] movingActualMark movingLaboratory movingU movingInv

theorem literal_mark_and_same_ambient_acceleration (p : ChartParameters) (r₀ : ℝ)
    (hr₀ : 0<r₀) (hd : p.d≠0) (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
    (hTube : ∀ u∈Ioo (-r₀) r₀,
      0<S p.S0 u^2-p.d^2 ∧ 0<1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    {j v : ℝ→MovingInput × MovingInput} {z : ℝ→MovingInput × MovingInput}
    {A : ℝ→MovingInput} {G G_y : MovingInput} {s y : ℝ}
    (hBranch : ∀ᶠ l in 𝓝 s, cx (j l).1∈Ioo (-r₀) r₀ ∧
      0<normSq p.κ (lieRate (movingU p) (movingInv p) (j l).2 (j l).1))
    (hj : ∀ᶠ l in 𝓝 s, HasDerivAt j (v l) l)
    (hv : HasDerivAt v (A y-G,deriv A y-G_y) s)
    (hJ : j s=z y) (hz : AnalyticAt ℝ z y)
    (hA : DifferentiableAt ℝ A y)
    (hΓ : targetVelocity (movingLaboratory p) (movingU p) (movingInv p) G (j s).1 =
      secondForm (movingLaboratory p) (movingU p) (movingInv p) (v s).1 (v s).1 (j s).1) :
    let X := fun t => (j t).1
    let V := fun t => (v t).1
    let W := ordinaryPathVelocity (movingLaboratory p) (movingU p) (movingInv p) X V
    let Aphys := targetVelocity (movingLaboratory p) (movingU p) (movingInv p) (A y) (j s).1
    ((∀ i, HasDerivAt (fun t => (W t).1 i) (Aphys.1 i) s) ∧
      HasDerivAt (fun t => (W t).2) Aphys.2 s) ∧
    HasDerivAt (deriv (movingActualMark p ∘ j))
      (covectorQ (movingActualMark p) z y (A y)+deriv
        (fun w => covectorP (movingActualMark p) (z w) (A w)) y+
        lowerRemainder (movingActualMark p) (z y) (v s) G G_y) s := by
  dsimp only
  constructor
  · let F := movingLaboratory p
    let U := movingU p
    let C := movingInv p
    let X := fun t => (j t).1
    let V := fun t => (v t).1
    let fstmap := ContinuousLinearMap.fst ℝ MovingInput MovingInput
    have hX : HasDerivAt X (V s) s :=
      fstmap.hasFDerivAt.comp_hasDerivAt s hj.self_of_nhds
    have hV : HasDerivAt V (A y-G) s := fstmap.hasFDerivAt.comp_hasDerivAt s hv
    have hF := actual_moving_full_target_analytic p
      (moving_actual_field_analytic p r₀ hr₀ hd hTube (j s).1 hBranch.self_of_nhds.1)
    have hphys := actual_path_acceleration F U C hF.lab hF.compact hF.inverse hF.inverseOn hX hV
    dsimp only at hphys
    have hs : targetVelocity F U C (A y-G) (j s).1+
        secondForm F U C (v s).1 (v s).1 (j s).1=
      targetVelocity F U C (A y) (j s).1 := by
      erw [←hΓ,←targetVelocity_add,sub_add_cancel]
    rw [hs] at hphys
    exact hphys
  · exact moving_source_registration_second_order p r₀ hr₀ hd ha hab hTube hBranch hj hv hJ hz hA

#print axioms literal_mark_and_same_ambient_acceleration

end
end SAQG.Sections.Gravity.MaterialGramConnection

