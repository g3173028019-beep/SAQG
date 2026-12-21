import S09Physical

/-! §9, lines 2728–2758. Second-harmonic specialization on the physical
normalized launch. Its source term, mixed matrix and Cramer solve all
refer to the same common cut. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.S09
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Sections.Gravity.MaterialGramProjection
open Matrix
namespace Preparation
variable {p : ChartParameters} (c : Preparation p)
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem second_harmonic_physical_limit
    (r : Reference) (α β c₁ c₂ η₁ η₂ ζ y : ℝ)
    (hr : c.q = temporalQuietRing 0 y)
    (hs : ∀ i, c.s i = actualHarmonicRingDirection i)
    (hM : AnalyticAt ℝ (movingActualMark p) (c.q,c.s 2))
    (hd : (analyticCKMatrix p (c.data.jet 0) (quietPhysicalSeed r 2 y)).det ≠ 0)
    (E : Fin 3 → Tangent) (P : Tangent →ₗ[ℝ] Col3)
    (hP : ∀ v i, P v i = targetPair p.κ (E i) v)
    (hE : ∀ i, targetPair p.κ (E i) (N p c.q) = 0)
    (E₁ E₂ E₃ : MI → Tangent)
    (hY : c.Y =ᶠ[𝓝 c.q] actualJointHarmonicLaunch 2 α β E₁ E₂ E₃)
    (e₁ : DifferentiableMaterialTest E₁ c.q)
    (e₂ : DifferentiableMaterialTest E₂ c.q)
    (e₃ : DifferentiableMaterialTest E₃ c.q)
    (anchor₁ : E₁ c.q = c.data.seed r y 0) (anchor₂ : E₂ c.q = c.data.seed r y 1)
    (f₁ : P (E₁ c.q) = ![1,0,0]) (f₂ : P (E₂ c.q) = ![0,1,0])
    (f₃ : P (E₃ c.q) = ![0,0,1])
    (g₁ : P (covariant (movingU p) (movingInv p) E₁ (c.s 2) c.q) = ![0,c₁,η₁])
    (g₂ : P (covariant (movingU p) (movingInv p) E₂ (c.s 2) c.q) = ![0,c₂,η₂])
    (hα : α≠0) (hβ : β≠0)
    (Xh : ℝ → H → MI) (q : H) (d : Fin 4→H) (A : ℝ→Fin 9→Tangent)
    (stationary : ∀ i j, targetPair p.κ (c.data.V 0) (actualLowerSpatial p (c.data.jet 0) i j)=0)
    (normal : ∀ a i j, targetPair p.κ (E a) (actualLowerSpatial p (c.data.jet 0) i j)=0)
    (hcut : ∀ᶠ e in 𝓝[≠] (0:ℝ),
      c.data.NativeCut r 2 ζ y e (Xh e) q d ∧
      (actualMaterialNineNormalMatrix p.κ (movingLaboratory p ∘ Xh e)
        (movingU p ∘ Xh e) (movingInv p ∘ Xh e) q d (A e)).det ≠ 0 ∧
      (∀ i, A e (Fin.natAdd 6 i) = c.data.corrected (E i) e)) :
    let η := Real.cos (2*y)/2*η₁ + Real.sin (2*y)*η₂
    let L := sourceLeadingMixedHarmonic 2 c₁ c₂ η y
    let X := actualHarmonicTransverseCorrection 0 0 y (movingU p) (movingInv p) E₁ E₂ P
    let Z := actualHarmonicTransverseCorrection 1 1 y (movingU p) (movingInv p) E₁ E₂ P
    (actualHarmonicGradientTemplate L X Z α⁻¹ β⁻¹).det ≠ 0 →
    Tendsto (fun e => actualSourceMixedTimeCoefficients
      (actualMaterialMissingArray p.κ (movingLaboratory p ∘ Xh e)
        (movingU p ∘ Xh e) (movingInv p ∘ Xh e) q d (A e))) (𝓝[≠] (0:ℝ))
      (𝓝 (finiteGradientTimeSolve L X Z (sourceLeadingTimeForcing 2 ζ y) (α⁻¹,β⁻¹))) := by
  intro η L X Z hL
  have G := c.data.second_harmonic_gradient α β c₁ c₂ η₁ η₂ y hα hβ (lift p c.Y)
    (lift_analytic p _ _ c.hF c.hD c.analytic).differentiableAt rfl (fun _ => rfl)
    hr hs E P hP E₁ E₂ E₃ (hY.symm.trans c.dec) e₁ e₂ e₃ f₁ f₂ f₃ g₁ g₂
  have D := c.data.reciprocal_drives r y E P hP (anchor₁ ▸ f₁) (anchor₂ ▸ f₂)
  have F := c.data.native_physical_limit r 2 ζ y hr c.hD c.analytic_data hM hd E hE D.1 D.2
    α β c₁ c₂ η X Z hα hβ (by simpa only [Nat.cast_ofNat] using hL)
    (by simpa only [Nat.cast_ofNat] using G) Xh q d A stationary normal hcut
  simp only [Nat.cast_ofNat] at F
  exact F

#print axioms second_harmonic_physical_limit
end Preparation
end
end SAQG.Sections.Gravity.MaterialGramConnection.S09
