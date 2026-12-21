import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.BilinearMap

/-! Original §9, lines 2848–2885. The Jacobi operator of the actual
pulled action is its exact second Fréchet derivative. The second jet of
the derivative-dependent output map multiplies the vanishing Euler
covector on shell. Admissible infinitesimal gauge orbits are null if
they are genuine locally invariant curves of the same output action. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
open Filter
open scoped Topology
namespace SAQG.Sections.Gravity.FixedBoundaryJacobi
noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def actionJacobi (I : X→ℝ) (x : X) : X →ₗ[ℝ] X →ₗ[ℝ] ℝ where
  toFun v := (fderiv ℝ (fderiv ℝ I) x v).toLinearMap
  map_add' v w := by rw [map_add]; rfl
  map_smul' c v := by rw [map_smul]; rfl

private theorem actionJacobi_apply (I : X→ℝ) (x v w : X) :
    actionJacobi I x v w=(fderiv ℝ (fderiv ℝ I) x v) w := rfl

theorem original_actual_Frechet_chain_second_jet
    (F : X→Y) (I : Y→ℝ) (F2 : ContDiff ℝ 2 F) (I2 : ContDiff ℝ 2 I)
    (x v w : X) :
    actionJacobi (I ∘ F) x v w =
      actionJacobi I (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) +
        fderiv ℝ I (F x) (fderiv ℝ (fderiv ℝ F) x v w) := by
  have Fd (y : X) := F2.differentiable (by decide) y
  have Id (y : Y) := I2.differentiable (by decide) y
  have E : fderiv ℝ (I ∘ F) = fun y => (fderiv ℝ I (F y)).comp (fderiv ℝ F y) := by
    funext y
    exact fderiv_comp y (Id (F y)) (Fd y)
  have FF : ContDiff ℝ 1 (fderiv ℝ F) := F2.fderiv_right (by decide)
  have II : ContDiff ℝ 1 (fderiv ℝ I) := I2.fderiv_right (by decide)
  have J := ((II.differentiable (by decide) (F x)).hasFDerivAt.comp x
    (Fd x).hasFDerivAt).clm_comp (FF.differentiable (by decide) x).hasFDerivAt
  have H := congrArg (fun T : X →L[ℝ] X →L[ℝ] ℝ => T v w) J.fderiv
  rw [actionJacobi_apply,actionJacobi_apply,E]
  rw [add_comm]
  exact H

theorem original_actual_on_shell_Frechet_Jacobi_pullback
    (F : X→Y) (I : Y→ℝ) (F2 : ContDiff ℝ 2 F) (I2 : ContDiff ℝ 2 I)
    (x : X) (onShell : fderiv ℝ I (F x)=0) (v w : X) :
    actionJacobi (I ∘ F) x v w =
      actionJacobi I (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  rw [original_actual_Frechet_chain_second_jet F I F2 I2,onShell]
  simp

theorem original_actual_on_shell_Jacobi_symmetric
    (I : X→ℝ) (I2 : ContDiff ℝ 2 I) (x v w : X) :
    actionJacobi I x v w=actionJacobi I x w v := by
  exact (I2.contDiffAt.isSymmSndFDerivAt (x:=x) (by simp)).eq v w

/-- The other printed Jacobi identity H T=0 follows for a true
admissible local action symmetry, not from covariance of a frozen
chart. The derivative of each symmetry is onto the same test domain. -/
theorem original_actual_Jacobi_annihilates_invariant_gauge_orbit
    (I : Y→ℝ) (I2 : ContDiff ℝ 2 I) (φ : ℝ→Y→Y)
    (y τ : Y) (atZero : φ 0 y=y) (onShell : fderiv ℝ I y=0)
    (g : HasDerivAt (fun t=>φ t y) τ 0)
    (admissible : ∀ᶠ t in 𝓝 (0:ℝ), I ∘ φ t=I ∧
      DifferentiableAt ℝ (φ t) y ∧ Function.Surjective (fderiv ℝ (φ t) y)) :
    actionJacobi I y τ=0 := by
  have H : (fun t=>fderiv ℝ I (φ t y))=ᶠ[𝓝 (0:ℝ)] (fun _=>0) := by
    filter_upwards [admissible] with t ht
    obtain ⟨inv,hd,onto⟩ := ht
    have D := congrArg (fun f : Y→ℝ=>fderiv ℝ f y) inv
    rw [fderiv_comp y (I2.differentiable (by decide) (φ t y)) hd,onShell] at D
    ext w
    obtain ⟨v,hv⟩ := onto w
    have J := congrArg (fun L : Y→L[ℝ]ℝ=>L v) D
    simpa [hv] using J
  have I1 : ContDiff ℝ 1 (fderiv ℝ I) := I2.fderiv_right (by decide)
  have J := (I1.differentiable (by decide) (φ 0 y)).hasFDerivAt.comp_hasDerivAt 0 g
  rw [atZero] at J
  have z := J.congr_of_eventuallyEq H.symm
  have z0 : HasDerivAt (fun _ : ℝ=>(0:Y→L[ℝ]ℝ)) 0 0 := hasDerivAt_const _ _
  have E := z.unique z0
  ext v
  simpa [actionJacobi_apply] using congrArg (fun L : Y→L[ℝ]ℝ=>L v) E

#print axioms original_actual_Frechet_chain_second_jet
#print axioms original_actual_on_shell_Frechet_Jacobi_pullback
#print axioms original_actual_on_shell_Jacobi_symmetric
#print axioms original_actual_Jacobi_annihilates_invariant_gauge_orbit
end
end SAQG.Sections.Gravity.FixedBoundaryJacobi
