import Release.InverseMoments
import Mathlib.MeasureTheory.Function.L2Space

/-! The literal record shift ητ/t in L²(dν), with dν=F dN.
The inverse moment is the one of the measured release measure. -/
namespace SAQG.Release.RecordShiftVector
open Filter MeasureTheory SAQG.Release.InverseMoments
open scoped ENNReal
noncomputable section

def shiftProfile (η τ : ℝ) (t : ℝ) : ℂ := ((η*τ)/t : ℝ)

theorem shift_profile_norm_exact (η τ t : ℝ) :
    ‖shiftProfile η τ t‖^2 = (η*τ)^2*kernel 1 0 t := by
  rw [shiftProfile,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  by_cases ht : t=0
  · simp [ht,kernel]
  · simp only [kernel,pow_one,add_zero]
    field_simp [ht]

theorem shift_profile_memLp (N : Measure ℝ) (F η τ : ℝ)
    (hN : Integrable (kernel 1 0) N) :
    MemLp (shiftProfile η τ) 2 (ENNReal.ofReal F • N) := by
  apply (memLp_two_iff_integrable_sq_norm
    (show Measurable (shiftProfile η τ) from by unfold shiftProfile; fun_prop).aestronglyMeasurable).2
  simpa only [shift_profile_norm_exact] using
    (hN.const_mul ((η*τ)^2)).smul_measure ENNReal.ofReal_ne_top

theorem real_record_shift_vector_exists (N : Measure ℝ) (F η τ : ℝ)
    (hN : Integrable (kernel 1 0) N) :
    ∃ z : Lp ℂ 2 (ENNReal.ofReal F • N), z =ᵐ[ENNReal.ofReal F • N] shiftProfile η τ :=
  let hz := shift_profile_memLp N F η τ hN
  ⟨hz.toLp _, hz.coeFn_toLp⟩

#print axioms shift_profile_norm_exact
#print axioms shift_profile_memLp
#print axioms real_record_shift_vector_exists
end
end SAQG.Release.RecordShiftVector
