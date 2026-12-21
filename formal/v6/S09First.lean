import S09FirstBounds
import S09Joined

/-! §9, 2594–2605 and 2631–2652. The source's first harmonic has
b=(1+αx)cos y and −∂yb=(1+αx)sin y. Its transverse corrections are
different from those of the second harmonic. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.S09
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

open Matrix

def firstTransverse (x z : Fin 3) (y : ℝ) (U Ui : MI→M3) (E₁ E₂ : MI→Tangent)
    (P : Tangent →ₗ[ℝ] Col3) : Mat3 :=
  Matrix.of (fun i j=>if j=z then Real.cos y *
      P (covariant U Ui E₁ (actualHarmonicRingDirection x) (actualHarmonicRingPoint y)) i +
      Real.sin y *
      P (covariant U Ui E₂ (actualHarmonicRingDirection x) (actualHarmonicRingPoint y)) i else 0)

theorem first_launch (α β : ℝ) (E₁ E₂ E₃ : MI → Tangent) (q : MI) :
    actualJointHarmonicLaunch 1 α β E₁ E₂ E₃ q =
    ((1+α*cx q)*Real.cos (cy q)) • E₁ q +
      ((1+α*cx q)*Real.sin (cy q)) • E₂ q + (β*cz q) • E₃ q := by
  simp [actualJointHarmonicLaunch,actualLaunchSeedOne,actualLaunchSeedTwo,actualLaunchSeedThree]

namespace Launch
variable {p : ChartParameters} (b : Launch p)
theorem first_harmonic_gradient
    (α β c₁ c₂ η₁ η₂ y : ℝ) (ha : α≠0) (hb : β≠0)
    (D : MI → MI) (hD : DifferentiableAt ℝ D b.q)
    (h₀ : D b.q = b.d) (hm : ∀ i, fderiv ℝ D b.q (b.s i) = b.dm i)
    (hq : b.q = actualHarmonicRingPoint y)
    (hs : ∀ i, b.s i = actualHarmonicRingDirection i)
    (E : Fin 3 → Tangent) (P : Tangent →ₗ[ℝ] Col3)
    (hP : ∀ v i, P v i = targetPair p.κ (E i) v)
    (E₁ E₂ E₃ : MI → Tangent)
    (hY : actualJointHarmonicLaunch 1 α β E₁ E₂ E₃ =ᶠ[𝓝 b.q] fun x => vel p x (D x))
    (e₁ : DifferentiableMaterialTest E₁ b.q)
    (e₂ : DifferentiableMaterialTest E₂ b.q)
    (e₃ : DifferentiableMaterialTest E₃ b.q)
    (f₁ : P (E₁ b.q) = ![1,0,0]) (f₂ : P (E₂ b.q) = ![0,1,0])
    (f₃ : P (E₃ b.q) = ![0,0,1])
    (g₁ : P (covariant (movingU p) (movingInv p) E₁ (b.s 2) b.q) = ![0,c₁,η₁])
    (g₂ : P (covariant (movingU p) (movingInv p) E₂ (b.s 2) b.q) = ![0,c₂,η₂]) :
    b.mixedJet E =
      actualHarmonicGradientTemplate (sourceLeadingMixedHarmonic 1 c₁ c₂
        (Real.cos y*η₁ + Real.sin y*η₂) y)
        (firstTransverse 0 0 y (movingU p) (movingInv p) E₁ E₂ P)
        (firstTransverse 1 1 y (movingU p) (movingInv p) E₁ E₂ P)
        α⁻¹ β⁻¹ * actualSourceGradientMatrix α β := by
  have j := b.mixed_derivative D hD h₀ hm _ hY
  rw [hq] at e₁ e₂ e₃ f₁ f₂ f₃
  rw [hq,hs] at g₁ g₂
  have J (i : Fin 3) : covariant (movingU p) (movingInv p)
      (actualJointHarmonicLaunch 1 α β E₁ E₂ E₃) (actualHarmonicRingDirection i)
        (actualHarmonicRingPoint y) = b.M' i := by
    rw [←hq,←hs]; exact j i

  let q := actualHarmonicRingPoint y
  let d := actualHarmonicRingDirection
  let U := movingU p
  let Ui := movingInv p
  have xx : b.M' 0 =
      ((α*Real.cos y) • E₁ q + Real.cos y • covariant U Ui E₁ (d 0) q) +
      ((α*Real.sin y) • E₂ q + Real.sin y • covariant U Ui E₂ (d 0) q) := by
    rw [← J]
    have T := original_actual_harmonic_launch_covariant_first_jet 1 α β y 0 1 0 U Ui E₁ E₂ E₃ e₁ e₂ e₃
    simpa [d,q,U,Ui,actualHarmonicRingDirection,actualHarmonicRingPoint] using T
  have zz : b.M' 1 =
      Real.cos y • covariant U Ui E₁ (d 1) q +
      Real.sin y • covariant U Ui E₂ (d 1) q + β • E₃ q := by
    rw [← J]
    have T := original_actual_harmonic_launch_covariant_first_jet 1 α β y 1 0 0 U Ui E₁ E₂ E₃ e₁ e₂ e₃
    simpa [d,q,U,Ui,actualHarmonicRingDirection,actualHarmonicRingPoint] using T
  have yy : b.M' 2 =
      ((-Real.sin y) • E₁ q + Real.cos y • covariant U Ui E₁ (d 2) q) +
      (Real.cos y • E₂ q + Real.sin y • covariant U Ui E₂ (d 2) q) := by
    rw [← J]
    have T := original_actual_harmonic_launch_covariant_first_jet 1 α β y 0 0 1 U Ui E₁ E₂ E₃ e₁ e₂ e₃
    simpa [d,q,U,Ui,actualHarmonicRingDirection,actualHarmonicRingPoint] using T
  ext i k
  rw [actualSourceGradientMatrix,Matrix.mul_diagonal,mixedJet,Matrix.of_apply,←hP]
  simp only [actualHarmonicGradientTemplate,Matrix.add_apply,Matrix.smul_apply,
    firstTransverse,Matrix.of_apply,smul_eq_mul]
  fin_cases k
  · change P (b.M' 0) i = _
    simp only [xx,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fin_cases i <;> simp [q,d,U,Ui,f₁,f₂,sourceLeadingMixedHarmonic] <;> field_simp [ha] <;> ring
  · fin_cases i <;> simp [zz,q,d,U,Ui,f₃,sourceLeadingMixedHarmonic] <;> field_simp [hb]
    ring
  · fin_cases i <;> simp [yy,q,d,U,Ui,f₁,f₂,g₁,g₂,sourceLeadingMixedHarmonic]
    ring

#print axioms first_harmonic_gradient
end Launch
end
end SAQG.Sections.Gravity.MaterialGramConnection.S09
