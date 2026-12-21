import Gravity.MaterialTubeMarkResidual
import Gravity.MaterialAnalyticConnectionDecode

/-! Actual §9 literal mark recovery for an existing compatible coordinate
tube. The correction is the actual decoded ambient connection. No solution
of the Cauchy problem is asserted here. -/
open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
noncomputable section
set_option maxHeartbeats 1250000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] movingActualMark decodedConnectionCorrection movingU movingInv

/-- The genuine first-jet registration on each line is propagated by
the two exact principal equations with the actual connection correction. -/
theorem recover_actual_mark_on_line (p : ChartParameters) (r₀ : ℝ)
    (hr₀ : 0<r₀) (hd : p.d≠0) (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
    (hTube : ∀ u∈Ioo (-r₀) r₀,
      0<S p.S0 u^2-p.d^2 ∧ 0<1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    (a b s₀ y : ℝ) (q qy qs qyy qsy A : ℝ→ℝ→MovingInput) (b₁ : ℝ→ℝ→ℝ)
    (hs₀ : s₀∈Ioo a b)
    (hchart : ∀ s∈Ioo a b, cx (q s y)∈Ioo (-r₀) r₀ ∧
      0<normSq p.κ (lieRate (movingU p) (movingInv p) (qy s y) (q s y)) ∧
      (offsetDecodedMatrix p (q s y)).det≠0)
    (hX : ∀ s∈Ioo a b, HasDerivAt (fun t => (q t y,qy t y)) (qs s y,qsy s y) s)
    (hZ : ∀ s∈Ioo a b, HasDerivAt (fun u => (q s u,qy s u)) (qy s y,qyy s y) y)
    (hW : ∀ s∈Ioo a b, HasDerivAt (fun u => (q s u,qs s u)) (qy s y,qsy s y) y)
    (hV : ∀ s∈Ioo a b, HasDerivAt (fun t => (qs t y,qsy t y))
      (A s y-decodedConnectionCorrection p (q s y) (qs s y),
        deriv (A s) y-deriv (fun u => decodedConnectionCorrection p (q s u) (qs s u)) y) s)
    (hA : ∀ s∈Ioo a b, DifferentiableAt ℝ (A s) y)
    (hFlux : ∀ s∈Ioo a b, (fun u => covectorP (movingActualMark p) (q s u,qy s u) (A s u))
      =ᶠ[𝓝 y] b₁ s)
    (hSecond : ∀ s∈Ioo a b,
      let j : LowerAngularJet MovingInput := ⟨q s y,qy s y,qyy s y,qs s y,qsy s y⟩
      localJetQ (movingActualMark p) j (A s y) =
        -deriv (b₁ s) y-localJetRemainder (movingActualMark p)
          (fun w => decodedConnectionCorrection p w.1 w.2) j)
    (hInit : movingActualMark p (q s₀ y,qy s₀ y)=0)
    (hInit' : deriv (fun s => movingActualMark p (q s y,qy s y)) s₀=0) :
    EqOn (fun s => movingActualMark p (q s y,qy s y)) (fun _ => 0) (Ioo a b) := by
  let M := movingActualMark p
  let Γ := fun w : MovingInput×MovingInput => decodedConnectionCorrection p w.1 w.2
  let j : ℝ→LowerAngularJet MovingInput :=
    fun s => ⟨q s y,qy s y,qyy s y,qs s y,qsy s y⟩
  have haM (s : ℝ) (hs : s∈Ioo a b) : AnalyticAt ℝ M (q s y,qy s y) :=
    actual_moving_mark_analytic p r₀ hr₀ hd ha hab hTube _ _ (hchart s hs).1 (hchart s hs).2.1
  refine recover_literal_mark_on_interval M Γ a b s₀ y
    (fun s => (q s y,qy s y)) (fun s => (qs s y,qsy s y))
    (fun s u => (q s u,qy s u)) (fun s u => (q s u,qs s u))
    A b₁ j hs₀ ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    hZ (fun _ _ => rfl) hW ?_ ?_ hV hA hFlux hSecond hInit hInit'
  · intro s hs
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact haM t ht
  · intro s hs
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact hX t ht
  · intro s hs
    have hf := actual_moving_full_target_analytic p
      (moving_actual_field_analytic p r₀ hr₀ hd hTube (q s y) (hchart s hs).1)
    exact (analytic_decodedConnectionCorrection p _ _ hf (hchart s hs).2.2).differentiableAt
  · intro s hs
    let pre : ((MovingInput×MovingInput)→L[ℝ]ℝ)→L[ℝ](MovingInput→L[ℝ]ℝ) :=
      (ContinuousLinearMap.compL ℝ MovingInput (MovingInput×MovingInput) ℝ).flip
        (ContinuousLinearMap.inr ℝ MovingInput MovingInput)
    exact (((pre.analyticAt _).comp (haM s hs).fderiv)).differentiableAt

#print axioms recover_actual_mark_on_line
end
end SAQG.Sections.Gravity.MaterialMarkRemainder
