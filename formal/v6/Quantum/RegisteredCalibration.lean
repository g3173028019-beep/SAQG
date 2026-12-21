import Quantum.AnalyticBridge
import CalibrationChain
import Mathlib.Data.Fintype.Lattice

/-! Integration check across Foundation (common preparation), Quantum
(measured mass and port), Dynamics (actual pair kernel), and Gravity
(registered-face area and charge). This is conditional on the physical
uniform lever and the specified reciprocal pair law, not a derivation of
either physical constitutive assumption. -/

open scoped BigOperators
open Set SAQG.Full.Dynamics SAQG.Sections.Gravity

namespace SAQG.Quantum

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem SpectralPort.has_positive_gap (s : SpectralPort ι) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ s.mass i^2 := by
  haveI : Nonempty ι := by
    by_contra h
    haveI := not_nonempty_iff.mp h
    have hs := s.unit
    simp at hs
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i => s.mass i^2)
  exact ⟨s.mass i^2, by have := s.positive i; positivity, hi⟩

theorem PreparedMass.registered_calibration
    {G Guide Record : Type u} (P : PreparedMass ι G Guide Record)
    {H T : Type} [DecidableEq H] (mesh : Mesh (K:=ℝ) (H:=H) (T:=T))
    (M rho ell : ℝ) (hrho : rho ≠ 0) (hell : ell ≠ 0)
    (hq : mesh.charge mesh.reference =
      rho*M*(ell*P.port.guideJ P.preparation.loads.x P.preparation.loads.a P.preparation.loads.b))
    (hA : mesh.registeredArea mesh.reference = 2*Real.pi*rho*ell) (h : H) :
    let x := P.preparation.loads.x
    let a := P.preparation.loads.a
    let b := P.preparation.loads.b
    let F := mesh.charge h/(2*mesh.registeredArea h)
    F = M*P.port.guideJ x a b/(4*Real.pi) ∧
      HasDerivWithinAt (pairKernelZ P.port.dynamics M x a b) F (Ioi 0) 0 := by
  dsimp only
  obtain ⟨δ, hd, hg⟩ := P.port.has_positive_gap
  rw [← P.port.dynamics_work] at hq ⊢
  refine SAQG.Comparison.same_preparation_calibration mesh P.port.dynamics M
    P.preparation.loads.x P.preparation.loads.a P.preparation.loads.b δ rho ell
    ?_ ?_ ?_ hd (P.port.dynamics_gap δ hg) hrho hell hq hA h
  · rw [P.hx]; exact mul_self_nonneg _
  · rw [P.ha]; exact mul_self_nonneg _
  · rw [P.hb]; exact mul_self_nonneg _

#print axioms PreparedMass.registered_calibration
end SAQG.Quantum
