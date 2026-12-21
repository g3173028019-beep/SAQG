import Foundation.CounterstreamMode
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The simple leading common root persists for the actual finite contact
determinant, after the exact blow-up ω=pv at p=0. -/
namespace SAQG.Foundation.CounterstreamMode
open Filter ContinuousLinearMap
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

def ribbonSymbol (ρ C T : ℂ) (v : ℂ) : ℂ :=
  ρ*v^2 - 2*C*v + T

def commonBlowup (d₁ d₂ : ℂ → ℂ) (g : ℂ) (u : ℂ × ℂ) : ℂ :=
  u.1^2*d₁ u.2*d₂ u.2 - g*(d₁ u.2+d₂ u.2)

private theorem complex_line_invertible (F : ℂ →L[ℂ] ℂ) (h : F 1≠0) : F.IsInvertible := by
  have e (t : ℂ) : F t=t*F 1 := by
    simpa only [smul_eq_mul,mul_one] using F.map_smul t (1:ℂ)
  have hi : Function.Injective F := by
    intro u v hu
    rw [e u,e v] at hu
    exact mul_right_cancel₀ h hu
  have hs : Function.Surjective F := by
    intro z
    refine ⟨z/F 1,?_⟩
    rw [e,div_mul_cancel₀ _ h]
  exact ⟨ContinuousLinearEquiv.ofBijective F (LinearMap.ker_eq_bot.2 hi)
    (LinearMap.range_eq_top.2 hs), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

theorem finite_contact_persistent_common_root (d₁ d₂ : ℂ → ℂ) (g v₀ a : ℂ)
    (h₁ : ContDiff ℂ 1 d₁) (h₂ : ContDiff ℂ 1 d₂) (hg : g≠0) (ha : a≠0)
    (h₀ : d₁ v₀+d₂ v₀=0)
    (hd : HasDerivAt (fun v => d₁ v+d₂ v) a v₀) :
    ∃ V : ℂ → ℂ, V 0=v₀ ∧ ContinuousAt V 0 ∧
      ∀ᶠ p in 𝓝 (0:ℂ),
        ((p^2*d₁ (V p))-g)*((p^2*d₂ (V p))-g)-g^2=0 := by
  let f := commonBlowup d₁ d₂ g
  let x := ((0:ℂ),v₀)
  let j : ℂ →L[ℂ] (ℂ × ℂ) := ContinuousLinearMap.inr ℂ ℂ ℂ
  have hC : ContDiff ℂ 1 f :=
    (((contDiff_fst.pow 2).mul (h₁.comp contDiff_snd)).mul (h₂.comp contDiff_snd)).sub
      (contDiff_const.mul ((h₁.add h₂).comp contDiff_snd))
  have C : ContDiffAt ℂ 1 f x := hC.contDiffAt
  have hF : f x=0 := by simp [f,x,commonBlowup,h₀]
  have hX : j v₀=x := rfl
  have hlo : HasDerivAt (fun v => f (j v)) (-g*a) v₀ := by
    have hh := hd.const_mul (-g)
    simpa [x,j,f,commonBlowup,neg_mul] using hh
  have hdf : DifferentiableAt ℂ f x := C.differentiableAt (by norm_num)
  have hcomp := hdf.hasFDerivAt.comp v₀ j.hasFDerivAt
  have hE : (fderiv ℂ f x).comp j =
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-g*a)) := by
    change HasFDerivAt (fun v => f (j v)) _ v₀ at hcomp
    exact hcomp.unique hlo.hasFDerivAt
  have hI : ((fderiv ℂ f x).comp (.inr ℂ ℂ ℂ)).IsInvertible := by
    apply complex_line_invertible
    change ((fderiv ℂ f x).comp j) 1 ≠ 0
    rw [hE]
    simp [hg,ha]
  have hn : (1 : WithTop ℕ∞)≠0 := by norm_num
  let V := C.implicitFunction hn hI
  have hV0 : V 0=v₀ := C.implicitFunction_apply_self hn hI
  have hV : ContinuousAt V 0 := (C.contDiffAt_implicitFunction hn hI).continuousAt
  have hZ : ∀ᶠ p in 𝓝 (0:ℂ), f (p,V p)=0 := by
    simpa only [V,x,hF] using C.eventually_apply_implicitFunction hn hI
  refine ⟨V,hV0,hV,hZ.mono ?_⟩
  intro p hp
  change p^2*d₁ (V p)*d₂ (V p)-g*(d₁ (V p)+d₂ (V p))=0 at hp
  linear_combination p^2*hp

#print axioms finite_contact_persistent_common_root
end
end SAQG.Foundation.CounterstreamMode
