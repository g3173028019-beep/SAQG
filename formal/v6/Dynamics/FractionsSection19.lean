import Dynamics.FractionsChosenSupport
import Dynamics.FractionsResolution
import Dynamics.FractionsReferenceIntegrability
import Dynamics.FractionsGuideMixture

/-! §19's main static estimate, with one actual Jacobi register chosen
before x is scanned. It compares the measured Stieltjes law itself to
positive finite quadrature using the same half-ordered spin fractions.
Both inertias here are divided by A₀=Mab/(32π²). The decoupled scalar
case correctly constructs no residual register. -/
namespace SAQG.Full.Dynamics.Fractions
open Set Filter MeasureTheory SAQG.Full.Dynamics
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1450000

def normalizedSection19Reference (ν : Measure ℝ) (x a b : ℝ) : ℝ :=
  ∫ y,continuousTwoFractionResponse (y+x) a b ∂ν

def normalizedSection19Finite (J : JacobiCoefficients) (R : ℕ) (hR : 0<R)
    (dA dB : ℕ) (p₀ y₀ cStar x a b : ℝ) : ℝ :=
  p₀*finiteTwoFractionResponse dA dB (y₀+x) a b+
    (1-p₀)*twoMidpointAverage dA dB (fun u v =>
      ∑ i : Fin R,jacobiWeights J R hR i*(jacobiGap J R (y₀+cStar) cStar i+(x+a*u+b*v))⁻¹)

theorem section19_original_finite_resolution
    (P : Support ℝ) (δ : ℝ) (hδ : 0<δ) (hg : ∀ j∈P.levels,δ≤j.mass^2)
    (xMax a b : ℝ) (dA dB R : ℕ) (hxMax : 0≤xMax)
    (ha : 0<a) (hb : 0<b) (hdA : 0<dA) (hdB : 0<dB) (hR : 0<R)
    (hp : guideAtomWeight P<1) :
    let y₀ := guideF P 0
    let p₀ := guideAtomWeight P
    let cStar := xMax+a+b
    let ν := (guideCDF P δ hδ hg).measure
    ∃ A : MeasuredJacobi (guideTransformedResidual P δ hδ hg cStar),
      (∀ i,A.active i) ∧ ∀ x,0≤x → x≤xMax →
        let w := y₀+x
        let ζ₀ := (cStar-x)/(y₀+cStar)
        let V := a^2/(dA:ℝ)^2+b^2/(dB:ℝ)^2
        let E := normalizedSection19Reference ν x a b-
          normalizedSection19Finite A.J R hR dA dB p₀ y₀ cStar x a b
        0<E ∧ E≤V/(12*w^3)+(1-p₀)*ζ₀^(2*R-1)/w ∧
          p₀*V/(12*(w+a+b)^3)≤E := by
  intro y₀ p₀ cStar ν
  have hy₀ : 0<y₀ := actual_guide_bottom_positive P δ hδ hg
  have hD' : 0<y₀+cStar :=
    add_pos_of_pos_of_nonneg hy₀ (add_nonneg (add_nonneg hxMax ha.le) hb.le)
  obtain ⟨A,hActive,hChoice⟩ := actual_guide_chosen_jacobi_spec P δ hδ hg cStar hp hD'
  refine ⟨A,hActive,?_⟩
  intro x hx hxM w ζ₀ V E
  have hw : 0<y₀+x := add_pos_of_pos_of_nonneg hy₀ hx
  let μ := guideResidual P δ hδ hg
  let Y := fun c => ∑ i : Fin R,jacobiWeights A.J R hR i*
      (jacobiGap A.J R (y₀+cStar) cStar i+c)⁻¹
  let hProb : IsProbabilityMeasure μ := actual_guide_residual_rank_mass P δ hδ hg hp
  have hp₁ := actual_guide_atom_pos_le_one P δ hδ hg
  have hS : ∀ᵐ y ∂μ,y₀≤y :=
    (actual_guide_residual_support P δ hδ hg).mono (fun _ hy => hy.le)
  have hI := continuousTwoFractionResponse_integrable μ y₀ x a b hw ha.le hb.le hS
  have hCut (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (v : ℝ) (hv : v∈Icc (0:ℝ) 1) :
      let exactVal := ∫ y,rigidProductReciprocal (y+x) a b u v ∂μ
      0≤exactVal-Y (x+a*u+b*v) ∧ exactVal-Y (x+a*u+b*v)≤ζ₀^(2*R-1)/w := by
    have hXL : x≤x+a*u+b*v := by linarith only [mul_nonneg ha.le hu.1,mul_nonneg hb.le hv.1]
    have hXC : x+a*u+b*v≤cStar := by
      dsimp only [cStar]
      linarith only [hxM,mul_le_of_le_one_right ha.le hu.2,mul_le_of_le_one_right hb.le hv.2]
    have h := hChoice R hR x (x+a*u+b*v) hw hXL hXC
    simpa only [Y,rigidProductReciprocal,add_assoc] using h
  have h := original_rigid_positive_resolution_bound μ y₀ x a b p₀ ζ₀ dA dB R hdA hdB
    hw ha hb hp₁.1 hp₁.2 hS hI Y hCut
  have hRef : normalizedSection19Reference ν x a b =
      p₀*continuousTwoFractionResponse w a b+(1-p₀)*(∫ y,continuousTwoFractionResponse (y+x) a b ∂μ) :=
    actual_guide_integral_atom_residual P δ hδ hg _ hI
  dsimp only [E]
  rw [hRef]
  simpa only [normalizedSection19Finite,V,ζ₀,w,mul_div_assoc,Y,μ] using h

theorem section19_original_scalar_resolution
    (P : Support ℝ) (δ : ℝ) (hδ : 0<δ) (hg : ∀ j∈P.levels,δ≤j.mass^2)
    (x a b : ℝ) (dA dB : ℕ) (hx : 0≤x)
    (ha : 0<a) (hb : 0<b) (hdA : 0<dA) (hdB : 0<dB) (hp : guideAtomWeight P=1) :
    let w := guideF P 0+x
    let ν := (guideCDF P δ hδ hg).measure
    let V := a^2/(dA:ℝ)^2+b^2/(dB:ℝ)^2
    let E := normalizedSection19Reference ν x a b-finiteTwoFractionResponse dA dB w a b
    0<E ∧ E≤V/(12*w^3) ∧ V/(12*(w+a+b)^3)≤E := by
  intro w ν V E
  have hn : ν=Measure.dirac (guideF P 0) := by
    unfold ν
    rw [actual_guide_measure_atom_residual P δ hδ hg,hp]
    simp
  have hE : E=continuousTwoFractionResponse w a b-finiteTwoFractionResponse dA dB w a b := by
    unfold E normalizedSection19Reference
    rw [hn,integral_dirac]
  have hw : 0<w := add_pos_of_pos_of_nonneg (actual_guide_bottom_positive P δ hδ hg) hx
  have h := original_two_fraction_midpoint_bounds dA dB hdA hdB w a b hw ha hb
  have hA : 0<(dA:ℝ) := by exact_mod_cast hdA
  have hB : 0<(dB:ℝ) := by exact_mod_cast hdB
  have hlo : 0<V/(12*(w+a+b)^3) := by dsimp only [V]; positivity
  rw [hE]
  exact ⟨hlo.trans_le h.1,h.2,h.1⟩

#print axioms section19_original_finite_resolution
#print axioms section19_original_scalar_resolution
end
end SAQG.Full.Dynamics.Fractions
