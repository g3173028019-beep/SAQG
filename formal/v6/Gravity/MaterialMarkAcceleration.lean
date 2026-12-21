import Gravity.MaterialMarkChart

/-! Specialized exact principal acceleration decomposition for the literal
registered mark on §9's actual moving field, with the differentiability of
its angular variational covector obtained from analyticity rather than assumed. -/

open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
noncomputable section
set_option maxHeartbeats 900000
set_option linter.constructorNameAsVariable false

attribute [local irreducible] movingActualMark movingU movingInv

theorem moving_source_registration_second_order (p : ChartParameters) (r₀ : ℝ)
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
    (hA : DifferentiableAt ℝ A y) :
    HasDerivAt (deriv (movingActualMark p ∘ j))
      (covectorQ (movingActualMark p) z y (A y)+
        deriv (fun w => covectorP (movingActualMark p) (z w) (A w)) y+
        lowerRemainder (movingActualMark p) (z y) (v s) G G_y) s := by
  have hM : ∀ᶠ l in 𝓝 s, AnalyticAt ℝ (movingActualMark p) (j l) := by
    filter_upwards [hBranch] with l h
    exact actual_moving_mark_analytic p r₀ hr₀ hd ha hab hTube (j l).1 (j l).2 h.1 h.2
  have hMy : AnalyticAt ℝ (movingActualMark p) (z y) := hJ ▸ hM.self_of_nhds
  exact second_jet_with_covariant_correction (E:=MovingInput) (movingActualMark p)
    hM hj hv hJ (differential_angular_covector (movingActualMark p) z y hMy hz) hA

#print axioms moving_source_registration_second_order

end
end SAQG.Sections.Gravity.MaterialMarkRemainder

