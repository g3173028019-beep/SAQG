import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! §11.2 physical finite solution quotient and true gauge-fixed history
Lebesgue transport. The lift/right-inverse and common current are the
explicit §9 interfaces; no time-derivative lift is treated as an
unrestricted equal-time coordinate Jacobian. -/
open MeasureTheory Matrix
open scoped Matrix
namespace SAQG.Sections.Gravity.Section11
set_option autoImplicit false
noncomputable section

section Solutions
variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Direct consequence of a right inverse to the measured solution map
and the common symplectic-current identity: the material null directions
are exactly the fibres over zero. -/
theorem original_material_current_null_iff_output_kernel
    (B : X →ₗ[ℝ] Y) (L : Y → X) (right : ∀ y, B (L y)=y)
    (ΩX : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (ΩY : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (current : ∀ x z, ΩX x z = ΩY (B x) (B z))
    (nondeg : ∀ y, (∀ z, ΩY y z=0) → y=0) :
    LinearMap.ker ΩX = LinearMap.ker B := by
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro H
    apply nondeg
    intro z
    rw [← right z, ← current, H, LinearMap.zero_apply]
  · intro H
    ext z
    rw [current, H, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]

def physicalLiftSolutionEquiv (B : X →ₗ[ℝ] Y) (L : Y → X) (right : ∀ y, B (L y)=y) :
    (X ⧸ LinearMap.ker B) ≃ₗ[ℝ] Y :=
  B.quotKerEquivOfSurjective (fun y => ⟨L y,right y⟩)

theorem original_lift_solution_quotient_measure_same_state
    (B : X →ₗ[ℝ] Y) (L : Y → X) (right : ∀ y, B (L y)=y)
    (J : Y →ₗ[ℝ] Y) (Jsq : ∀ y, J (J y)=-y)
    (ΩX : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (ΩY : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (current : ∀ x z, ΩX x z = ΩY (B x) (B z))
    (P : ∀ x, 0 ≤ ΩY x (J x)) :
    let e := physicalLiftSolutionEquiv B L right
    let JX := e.symm.toLinearMap.comp (J.comp e.toLinearMap)
    (∀ x, JX (JX x)=-x) ∧
      (∀ x z, ΩX x z=ΩY (e (Submodule.Quotient.mk x)) (e (Submodule.Quotient.mk z))) ∧
      (∀ x, 0≤ΩY (e x) (e (JX x))) ∧
      (∀ x z, B x=B z → ∀ y, ΩX x y=ΩX z y) := by
  dsimp only
  let e := physicalLiftSolutionEquiv B L right
  have he (x : X) : e (Submodule.Quotient.mk x)=B x :=
    LinearMap.quotKerEquivOfSurjective_apply_mk B _ x
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    change e.symm (J (e (e.symm (J (e x))))) = -x
    rw [e.apply_symm_apply, Jsq, map_neg, e.symm_apply_apply]
  · intro x z
    rw [he x,he z,current]
  · intro x
    change 0 ≤ ΩY (e x) (e (e.symm (J (e x))))
    rw [e.apply_symm_apply]
    exact P _
  · intro x z H y
    rw [current,current,H]
end Solutions

section Histories
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem original_finite_symplectic_coordinate_pullback
    (B W : Matrix ι ι ℝ) (x z : ι → ℝ) :
    x ⬝ᵥ ((Bᵀ*W*B) *ᵥ z) = (B *ᵥ x) ⬝ᵥ (W *ᵥ (B *ᵥ z)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- Absolute symplectic determinant density, equivalently the absolute
Pfaffian convention on nondegenerate real skew forms. The proof uses
the orientiation-insensitive square of that density. -/
def physicalSymplecticDensity (Ω : Matrix ι ι ℝ) : ℝ := Real.sqrt |Ω.det|

theorem original_finite_liouville_density_transport (B Ω : Matrix ι ι ℝ) :
    physicalSymplecticDensity (Bᵀ * Ω * B) = |B.det| * physicalSymplecticDensity Ω := by
  rw [physicalSymplecticDensity, det_mul, det_mul, det_transpose,
    show B.det * Ω.det * B.det = (B.det^2)*Ω.det by ring,
    abs_mul, abs_pow, Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg _),
    physicalSymplecticDensity]

theorem original_history_stationary_amplitude_normalization (P H : Matrix ι ι ℝ)
    (hp : P.det≠0) :
    |P.det| / Real.sqrt |(Pᵀ*H*P).det| = 1 / Real.sqrt |H.det| := by
  change |P.det| / physicalSymplecticDensity (Pᵀ*H*P) = 1 / physicalSymplecticDensity H
  rw [original_finite_liouville_density_transport]
  calc
    _ = (|P.det| * 1) / (|P.det| * physicalSymplecticDensity H) := by rw [mul_one]
    _ = _ := mul_div_mul_left _ _ (abs_ne_zero.mpr hp)

theorem original_history_weighted_lebesgue_pushforward (P : Matrix ι ι ℝ) (hp : P.det ≠ 0) :
    Measure.map P.mulVecLin (ENNReal.ofReal |P.det| • volume) = volume := by
  have HM : Measurable P.mulVecLin := by fun_prop
  rw [Measure.map_smul _ HM.aemeasurable, Real.map_matrix_volume_pi_eq_smul_volume_pi hp,
    smul_smul,abs_inv,← ENNReal.ofReal_mul (abs_nonneg _),mul_inv_cancel₀ (abs_ne_zero.mpr hp),
    ENNReal.ofReal_one,one_smul]

/-- Positive/negative inertial subspaces correspond via the very same
history map (when invertible); not assigned by cancelling a determinant. -/
theorem original_history_sign_transport (P H : Matrix ι ι ℝ) (hp : P.det≠0)
    (s : Submodule ℝ (ι → ℝ)) (a : ℝ) :
    (∀ x∈s, x≠0 → 0 < a*(x ⬝ᵥ ((Pᵀ*H*P) *ᵥ x))) ↔
    (∀ y∈s.map P.mulVecLin, y≠0 → 0 < a*(y ⬝ᵥ (H *ᵥ y))) := by
  simp_rw [original_finite_symplectic_coordinate_pullback]
  constructor
  · intro T y hy hy0
    obtain ⟨x,hx,rfl⟩ := (Submodule.mem_map.1 hy)
    exact T x hx (fun h => hy0 (by rw [h,map_zero]))
  · intro T x hx hx0
    have H0 : P.mulVecLin x ≠ 0 := by
      intro z
      apply hx0
      exact Matrix.mulVec_injective_of_det_ne_zero hp (by simpa using z)
    exact T _ (Submodule.mem_map_of_mem hx) H0
end Histories

end
end SAQG.Sections.Gravity.Section11

#print axioms SAQG.Sections.Gravity.Section11.original_material_current_null_iff_output_kernel
#print axioms SAQG.Sections.Gravity.Section11.original_lift_solution_quotient_measure_same_state
#print axioms SAQG.Sections.Gravity.Section11.original_finite_symplectic_coordinate_pullback
#print axioms SAQG.Sections.Gravity.Section11.original_finite_liouville_density_transport
#print axioms SAQG.Sections.Gravity.Section11.original_history_stationary_amplitude_normalization
#print axioms SAQG.Sections.Gravity.Section11.original_history_weighted_lebesgue_pushforward
#print axioms SAQG.Sections.Gravity.Section11.original_history_sign_transport
