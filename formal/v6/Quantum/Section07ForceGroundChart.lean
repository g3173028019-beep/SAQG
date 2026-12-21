import Quantum.Section07MeasuredGround
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Actual finite eigenproblem for A-jG. Its normalization fixes a
complex gauge first; the full derivative is an isomorphism from the
simple actual ground, with no chosen analytic eigenbranch. -/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace Topology
open Filter ContinuousLinearMap InnerProductSpace
namespace SAQG.Quantum.Section07

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev ForceChartInput (E : Type*) := ℂ×(ℂ×E)

def actualForceResidual (A G : E→L[ℂ]E) (Ω : E) (x : ForceChartInput E) : ForceChartInput E :=
  (x.1,⟪Ω,x.2.2⟫_ℂ-1,A x.2.2-x.1 • G x.2.2-x.2.1 • x.2.2)

def actualForceLinearization (A G : E→L[ℂ]E) (Ω : E) :
    ForceChartInput E→L[ℂ]ForceChartInput E :=
  let p := fst ℂ ℂ (ℂ×E)
  let q := (fst ℂ ℂ E).comp (snd ℂ ℂ (ℂ×E))
  let w := (snd ℂ ℂ E).comp (snd ℂ ℂ (ℂ×E))
  p.prod (((innerSL ℂ Ω).comp w).prod
    ((A.comp w-p.smulRight (G Ω))-q.smulRight Ω))

theorem actual_force_linearization_apply (A G : E→L[ℂ]E) (Ω : E) (x : ForceChartInput E) :
    actualForceLinearization A G Ω x =
      (x.1,⟪Ω,x.2.2⟫_ℂ,A x.2.2-x.1 • G Ω-x.2.1 • Ω) := rfl

theorem original_force_constraint_derivative (A G : E→L[ℂ]E) (Ω : E) :
    HasStrictFDerivAt (actualForceResidual A G Ω) (actualForceLinearization A G Ω) (0,0,Ω) := by
  let x : ForceChartInput E := (0,0,Ω)
  let p := fst ℂ ℂ (ℂ×E)
  let q := (fst ℂ ℂ E).comp (snd ℂ ℂ (ℂ×E))
  let w := (snd ℂ ℂ E).comp (snd ℂ ℂ (ℂ×E))
  have hP := p.hasStrictFDerivAt (x:=x)
  have hQ := q.hasStrictFDerivAt (x:=x)
  have hW := w.hasStrictFDerivAt (x:=x)
  have hG := (G.comp w).hasStrictFDerivAt (x:=x)
  have hA := (A.comp w).hasStrictFDerivAt (x:=x)
  have hI := ((innerSL ℂ Ω).comp w).hasStrictFDerivAt (x:=x)
  have h :=
    hP.prodMk ((hI.sub_const (1:ℂ)).prodMk ((hA.sub (hP.smul hG)).sub (hQ.smul hW)))
  have hp0 : p x=0 := rfl
  have hq0 : q x=0 := rfl
  have hw0 : w x=Ω := rfl
  have hGw0 : (G.comp w) x=G Ω := rfl
  rw [hp0,hq0,hw0,hGw0,zero_smul,zero_smul,zero_add,zero_add] at h
  exact h

theorem original_force_constraint_invertible [FiniteDimensional ℂ E]
    (A G : E→L[ℂ]E) (hA : A.toLinearMap.IsSymmetric)
    (Ω : E) (hΩ : ‖Ω‖=1) (h0 : A Ω=0)
    (hSimple : ∀ z : E, ⟪Ω,z⟫_ℂ=0 → A z=0 → z=0) :
    ∃ L : ForceChartInput E ≃L[ℂ] ForceChartInput E,
      (L : ForceChartInput E→L[ℂ]ForceChartInput E)=actualForceLinearization A G Ω := by
  let J := actualForceLinearization A G Ω
  have hInject : Function.Injective J := by
    apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective J.toLinearMap)
    rw [LinearMap.ker_eq_bot']
    intro x hx
    change actualForceLinearization A G Ω x=0 at hx
    rw [actual_force_linearization_apply] at hx
    have hp : x.1=0 := congrArg Prod.fst hx
    have hi : ⟪Ω,x.2.2⟫_ℂ=0 := congrArg (fun y : ForceChartInput E=>y.2.1) hx
    have hR : A x.2.2-x.1 • G Ω-x.2.1 • Ω=0 :=
      congrArg (fun y : ForceChartInput E=>y.2.2) hx
    rw [hp,zero_smul,sub_zero,sub_eq_zero] at hR
    have hs : ⟪Ω,A x.2.2⟫_ℂ=0 := by
      have hs0 : ⟪A Ω,x.2.2⟫_ℂ=⟪Ω,A x.2.2⟫_ℂ := hA Ω _
      rw [h0,inner_zero_left] at hs0
      exact hs0.symm
    rw [hR,inner_smul_right,ground_expectation_one Ω hΩ,mul_one] at hs
    have hz : x.2.2=0 := hSimple _ hi (by rw [hR,hs,zero_smul])
    exact Prod.ext hp (Prod.ext hs hz)
  exact ⟨(LinearEquiv.ofInjectiveEndo J.toLinearMap hInject).toContinuousLinearEquiv,rfl⟩

#print axioms original_force_constraint_derivative
#print axioms original_force_constraint_invertible
end SAQG.Quantum.Section07
