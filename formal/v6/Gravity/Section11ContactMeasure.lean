import Gravity.Section11ResolvedRows
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-! §11.1 canonical auxiliary contact sector on actual resolved copies.
The unnormalized delta measure is obtained from physical delta of the
constraint by affine inverse, with the explicit reciprocal Jacobian.
The Dirac factor cancels the reciprocal only for this auxiliary law. -/
open MeasureTheory
open scoped ENNReal
namespace SAQG.Sections.Gravity.Section11
set_option autoImplicit false
noncomputable section

def contactConstraint (ρ j m : ℝ) : ℝ := ρ*m-j

def contactDelta (ρ j : ℝ) : Measure ℝ :=
  ENNReal.ofReal ρ⁻¹ • Measure.map (fun y : ℝ => (y+j)/ρ) (Measure.dirac 0)

def canonicalContactMeasure (ρ j : ℝ) : Measure (ℝ×ℝ) :=
  (ENNReal.ofReal ρ • contactDelta ρ j).prod (Measure.dirac 0)

theorem actual_contact_delta_lives_on_constraint (ρ j : ℝ) (hρ : 0<ρ) :
    Measure.map (contactConstraint ρ j) (contactDelta ρ j) =
      ENNReal.ofReal ρ⁻¹ • Measure.dirac 0 := by
  unfold contactDelta contactConstraint
  have M : Measurable (fun m : ℝ => ρ*m-j) := by fun_prop
  rw [Measure.map_smul _ M.aemeasurable, Measure.map_map M (by fun_prop)]
  have E : ((fun m : ℝ => ρ*m-j) ∘ (fun y : ℝ => (y+j)/ρ)) = id := by
    funext y
    change ρ*((y+j)/ρ)-j=y
    field_simp
    ring
  rw [E,Measure.map_id]

theorem original_contact_second_class_delta_cancels (ρ j : ℝ) (hρ : 0<ρ) :
    canonicalContactMeasure ρ j = Measure.dirac (j/ρ, 0) := by
  unfold canonicalContactMeasure contactDelta
  have D : Measure.map (fun y : ℝ => (y+j)/ρ) (Measure.dirac 0) = Measure.dirac (j/ρ) := by
    rw [Measure.map_dirac (0:ℝ)]
    simp
  rw [D, smul_smul, ← ENNReal.ofReal_mul hρ.le, mul_inv_cancel₀ hρ.ne',
    ENNReal.ofReal_one, one_smul, Measure.dirac_prod_dirac]

def contactPhase (ħ ρ j m : ℝ) : ℂ :=
  Complex.exp ((((j*m-ρ*m^2/2)/ħ:ℝ):ℂ) * Complex.I)

def actualAuxiliaryContactAmplitude (ħ ρ j : ℝ) : ℂ :=
  ∫ p, contactPhase ħ ρ j p.1 ∂canonicalContactMeasure ρ j

theorem original_contact_one_sample_exact_phase (ħ ρ j : ℝ) (hρ : 0<ρ) :
    actualAuxiliaryContactAmplitude ħ ρ j = Complex.exp (((j^2/(2*ħ*ρ):ℝ):ℂ) * Complex.I) := by
  rw [actualAuxiliaryContactAmplitude, original_contact_second_class_delta_cancels ρ j hρ,
    integral_dirac]
  unfold contactPhase
  congr 2
  by_cases hħ : ħ=0
  · simp [hħ]
  field_simp
  ring

def actualResolvedContactAmplitude {ι : Type*} [Fintype ι]
    (ħ : ℝ) (ρ j : ι → ℝ) : ℂ := ∏ i, actualAuxiliaryContactAmplitude ħ (ρ i) (j i)

theorem original_canonical_contact_phase_ratio {ι : Type*} [Fintype ι]
    (ħ : ℝ) (ρ j : ι → ℝ) (hρ : ∀ i, 0<ρ i) :
    actualResolvedContactAmplitude ħ ρ j / actualResolvedContactAmplitude ħ ρ 0 =
      Complex.exp ((∑ i, ((j i)^2/(2*ħ*ρ i):ℝ):ℂ) * Complex.I) := by
  have E (v : ι → ℝ) : actualResolvedContactAmplitude ħ ρ v =
      Complex.exp ((∑ i, ((v i)^2/(2*ħ*ρ i):ℝ):ℂ) * Complex.I) := by
    unfold actualResolvedContactAmplitude
    simp_rw [original_contact_one_sample_exact_phase ħ _ _ (hρ _)]
    rw [Finset.sum_mul, Complex.exp_sum]
  simp [E]

/-- For a fixed prescribed stiffness, the auxiliary *algebraic* solution
has multiplication by 1/ρ as its response for every Fourier label.
There is no kinetic denominator with a dynamical pole. -/
theorem original_auxiliary_contact_no_propagating_pole (ρ : ℝ) (hρ : 0<ρ) :
    Differentiable ℂ (fun _ : ℂ => ((ρ⁻¹ : ℝ) : ℂ)) ∧
      ∀ z w : ℂ, (ρ:ℂ)*w=z ↔ w=((ρ⁻¹ : ℝ):ℂ)*z := by
  refine ⟨differentiable_const _,?_⟩
  intro z w
  push_cast
  have H : (ρ:ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  rw [eq_inv_mul_iff_mul_eq₀ H]

end
end SAQG.Sections.Gravity.Section11

#print axioms SAQG.Sections.Gravity.Section11.actual_contact_delta_lives_on_constraint
#print axioms SAQG.Sections.Gravity.Section11.original_contact_second_class_delta_cancels
#print axioms SAQG.Sections.Gravity.Section11.original_contact_one_sample_exact_phase
#print axioms SAQG.Sections.Gravity.Section11.original_canonical_contact_phase_ratio
#print axioms SAQG.Sections.Gravity.Section11.original_auxiliary_contact_no_propagating_pole
