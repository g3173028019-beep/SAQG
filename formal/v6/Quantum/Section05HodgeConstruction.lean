import Quantum.Section05HodgeShell

/-! Intrinsic oriented 2-sheet Hodge operators from exterior
differentiation and the Hodge-star maps themselves. The codifferentials
are constructed as −*d*, rather than postulated to intertwine. -/
noncomputable section
namespace SAQG.Quantum.Section05
variable {V₀ V₁ V₂ : Type*}
  [AddCommGroup V₀] [Module ℝ V₀] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]

def HodgeSheetMaps.fromOrientedStars (d₀ : V₀→ₗ[ℝ] V₁) (d₁ : V₁→ₗ[ℝ] V₂)
    (star₀ : V₀≃ₗ[ℝ] V₂) (star₁ : V₁→ₗ[ℝ] V₁)
    (dd : ∀ f,d₁ (d₀ f)=0) (J : ∀ a,star₁ (star₁ a)=-a) :
    HodgeSheetMaps V₀ V₁ V₂ where
  d₀ := d₀
  d₁ := d₁
  δ₁ := -(star₀.symm.toLinearMap.comp (d₁.comp star₁))
  δ₂ := -(star₁.comp (d₀.comp star₀.symm.toLinearMap))
  star₀ := star₀
  dd := dd
  δδ := by
    intro g
    change -star₀.symm (d₁ (star₁ (-star₁ (d₀ (star₀.symm g)))))=0
    rw [map_neg,J,neg_neg,dd,map_zero,neg_zero]
  starLap := by
    intro f
    change d₁ (-star₁ (d₀ (star₀.symm (star₀ f))))=star₀ (-star₀.symm (d₁ (star₁ (d₀ f))))
    rw [LinearEquiv.symm_apply_apply,map_neg,map_neg,LinearEquiv.apply_symm_apply]

def orientedConformalJacobian (a b : ℝ) : ℝ×ℝ → ℝ×ℝ :=
  fun v=>(a*v.1-b*v.2,b*v.1+a*v.2)
def pullbackCoordinateOneForm (a b : ℝ) (v : ℝ×ℝ) : ℝ×ℝ :=
  (a*v.1+b*v.2,-b*v.1+a*v.2)
def starCoordinateOneForm (v : ℝ×ℝ) : ℝ×ℝ := (-v.2,v.1)

theorem actual_oriented_conformal_star_transition (a b ρ u g : ℝ)
    (v : ℝ×ℝ) (hρ : 0<ρ) (hJ : 0<a^2+b^2) :
    pullbackCoordinateOneForm a b (starCoordinateOneForm v)=
      starCoordinateOneForm (pullbackCoordinateOneForm a b v) ∧
    (a^2+b^2)*(ρ*u)=(ρ*(a^2+b^2))*u ∧
    (a^2+b^2)*g/(ρ*(a^2+b^2))=g/ρ := by
  refine ⟨?_,?_,?_⟩
  · apply Prod.ext <;> unfold starCoordinateOneForm pullbackCoordinateOneForm <;> ring
  · ring
  · field_simp [hρ.ne',hJ.ne']

#print axioms HodgeSheetMaps.fromOrientedStars
#print axioms actual_oriented_conformal_star_transition
end SAQG.Quantum.Section05
