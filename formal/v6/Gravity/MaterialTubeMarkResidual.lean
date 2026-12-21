import Gravity.MaterialGramResiduals
import Gravity.MaterialCKJetOrder

/-! The genuine literal mark has zero second extension derivative for
solutions satisfying both source registration rows. With compatible
initial value and first extension derivative this recovers the mark
on an interval, independently of how existence was obtained. -/
open Set Filter
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialGramConnection
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Initial compatibility and the two actual second registration rows
recover the literal mark on each material line.  The angular flux is
an equality of germs before its derivative is taken. -/
theorem recover_literal_mark_on_interval (M : E×E→ℝ) (Γ : E×E→E)
    (a b s₀ y : ℝ) (X V : ℝ→E×E)
    (z w : ℝ→ℝ→E×E) (A : ℝ→ℝ→E) (b₁ : ℝ→ℝ→ℝ)
    (j : ℝ→LowerAngularJet E)
    (hs₀ : s₀∈Ioo a b)
    (hMA : ∀ s∈Ioo a b, ∀ᶠ t in 𝓝 s, AnalyticAt ℝ M (X t))
    (hX : ∀ s∈Ioo a b, ∀ᶠ t in 𝓝 s, HasDerivAt X (V t) t)
    (hX0 : ∀ s∈Ioo a b, X s=z s y)
    (hV0 : ∀ s∈Ioo a b, V s=((j s).qs,(j s).qsy))
    (hZ0 : ∀ s∈Ioo a b, z s y=((j s).q,(j s).qy))
    (hZ : ∀ s∈Ioo a b, HasDerivAt (z s) ((j s).qy,(j s).qyy) y)
    (hW0 : ∀ s∈Ioo a b, w s y=((j s).q,(j s).qs))
    (hW : ∀ s∈Ioo a b, HasDerivAt (w s) ((j s).qy,(j s).qsy) y)
    (hΓ : ∀ s∈Ioo a b, DifferentiableAt ℝ Γ ((j s).q,(j s).qs))
    (hP : ∀ s∈Ioo a b, DifferentiableAt ℝ (covectorP M) ((j s).q,(j s).qy))
    (hV : ∀ s∈Ioo a b, HasDerivAt V
      (A s y-Γ (w s y),deriv (A s) y-deriv (fun u => Γ (w s u)) y) s)
    (hA : ∀ s∈Ioo a b, DifferentiableAt ℝ (A s) y)
    (hFlux : ∀ s∈Ioo a b, (fun u => covectorP M (z s u) (A s u)) =ᶠ[𝓝 y] b₁ s)
    (hSecond : ∀ s∈Ioo a b, localJetQ M (j s) (A s y) =
      -deriv (b₁ s) y-localJetRemainder M Γ (j s))
    (hInit : M (X s₀)=0) (hInit' : deriv (M ∘ X) s₀=0) :
    EqOn (M ∘ X) (fun _ => 0) (Ioo a b) := by
  have hDD (s : ℝ) (hs : s∈Ioo a b) : HasDerivAt (deriv (M ∘ X)) 0 s := by
    have hD := mark_order_two_normal_form M Γ (z s) (w s) (A s) (b₁ s) s y (j s)
      (hMA s hs) (hX s hs) (hX0 s hs) (hV0 s hs) (hZ0 s hs) (hZ s hs)
      (hW0 s hs) (hW s hs) (hΓ s hs) (hP s hs) (hV s hs) (hA s hs) (hFlux s hs)
    rw [hSecond s hs] at hD
    convert hD using 1 <;> ring
  have hDC : DifferentiableOn ℝ (deriv (M ∘ X)) (Ioo a b) :=
    fun s hs => (hDD s hs).differentiableAt.differentiableWithinAt
  have hMC : DifferentiableOn ℝ (M ∘ X) (Ioo a b) := by
    intro s hs
    exact ((hMA s hs).self_of_nhds.differentiableAt.comp s
      ((hX s hs).self_of_nhds.differentiableAt)).differentiableWithinAt
  exact recover_zero_from_second_deriv hs₀ hMC hDC (fun s hs => (hDD s hs).deriv) hInit hInit'

#print axioms recover_literal_mark_on_interval
end
end SAQG.Sections.Gravity.MaterialMarkRemainder

