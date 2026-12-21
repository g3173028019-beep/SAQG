import Dynamics.Analytic
import Quantum.SharedCharge
import Gravity.ReggeChain
import Mathlib.Tactic

/-! Cross-check of the fixed-preparation comparison, not an unconditional
material or continuum realization. Uses the same spectral support, reference
lever and registered hinge in one quantified statement. -/
namespace SAQG.Comparison
open SAQG.Full.Dynamics SAQG.Sections.Gravity Set

/-- Part I §7, Part II §8 and Part III §13, with the stated uniform matching of
the occupied guide and the reference hinge. The hinge formula is derived from
the actual Gauss propagation theorem and the pair slope is the proven right
derivative of the two-dimensional integral. `hq` and `hA` are the independent
charge and area readings, not assumed equality of the final coefficients. -/
theorem same_preparation_calibration
    {H T : Type} [DecidableEq H] (mesh : Mesh (K:=ℝ) (H:=H) (T:=T))
    (P : Support ℝ) (M x a b δ ρ ℓ : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hgap : ∀ j ∈ P.levels, δ ≤ j.mass^2)
    (hr : ρ ≠ 0) (hℓ : ℓ ≠ 0)
    (hq : mesh.charge mesh.reference = ρ*M*(ℓ*guideWorkJ P x a b))
    (hA : mesh.registeredArea mesh.reference = 2*Real.pi*ρ*ℓ)
    (h : H) :
    let F := mesh.charge h/(2*mesh.registeredArea h)
    F = M*guideWorkJ P x a b/(4*Real.pi) ∧
      HasDerivWithinAt (pairKernelZ P M x a b) F (Ioi 0) 0 := by
  dsimp only
  have refReading := SAQG.Quantum.uniform_calibration
    M ρ ℓ (ℓ*guideWorkJ P x a b) Real.pi hr hℓ Real.pi_ne_zero
  have hcancel : ℓ*guideWorkJ P x a b/ℓ = guideWorkJ P x a b :=
    mul_div_cancel_left₀ _ hℓ
  rw [hcancel] at refReading
  have hrati : mesh.charge h/(2*mesh.registeredArea h) =
        mesh.charge mesh.reference/(2*mesh.registeredArea mesh.reference) := by
    rw [mesh.global_ratio h]
    unfold Mesh.calibratedGain
    field_simp [mesh.areaNe h, mesh.areaNe mesh.reference]
  have eqF : mesh.charge h/(2*mesh.registeredArea h) =
      M*guideWorkJ P x a b/(4*Real.pi) := by
    rw [hrati, hq, hA, refReading]
    ring
  exact ⟨eqF, eqF.symm ▸ pair_calibration P M x a b δ hx ha hb hδ hgap⟩
#print axioms same_preparation_calibration
end SAQG.Comparison
