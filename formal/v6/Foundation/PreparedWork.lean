import Foundation.BoundStateWork

/-! The measured rank-one weight of the normalized **full-planar**
bound eigenstate, and the three different J derivatives. -/
set_option autoImplicit false
namespace SAQG.Foundation.PreparedWork
open MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate
open AreaHilbert LogPolar PlanarFourier PlanarResolvent
open PlanarSelfAdjoint CanonicalContact CanonicalBoundRoot ContactAnalysis
open BoundStateWork

noncomputable def boundVector {w lam d : ℝ} (hw : 0 < w)
    (hl : 0 < lam) (hd : 0 < d) (a₁ a₂ : ℝ) : PlanarL2 :=
  planarResolvent hl.le hd (planarPrepared hw a₁ a₂)

noncomputable def normalizedBound {w lam d : ℝ} (hw : 0 < w)
    (hl : 0 < lam) (hd : 0 < d) (a₁ a₂ : ℝ) : PlanarL2 :=
  (((‖boundVector hw hl hd a₁ a₂‖⁻¹ : ℝ)) : ℂ) • boundVector hw hl hd a₁ a₂

theorem boundVector_nonzero {w lam d : ℝ} (hw : 0 < w)
    (hl : 0 < lam) (hd : 0 < d) (a₁ a₂ : ℝ) :
    boundVector hw hl hd a₁ a₂ ≠ 0 :=
  planarResolvent_nonzero hl.le hd (planarPrepared_nonzero hw a₁ a₂)

theorem normalizedBound_norm {w lam d : ℝ} (hw : 0 < w)
    (hl : 0 < lam) (hd : 0 < d) (a₁ a₂ : ℝ) :
    ‖normalizedBound hw hl hd a₁ a₂‖ = 1 := by
  have hr := norm_pos_iff.mpr (boundVector_nonzero hw hl hd a₁ a₂)
  unfold normalizedBound
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.2 hr.le),inv_mul_cancel₀ hr.ne']

theorem boundVector_preparedP {w lam d : ℝ} (hw : 0 < w)
    (hl : 0 < lam) (hd : 0 < d) (a₁ a₂ J : ℝ)
    (hroot : 1 = J * physicalGapKernel lam d (a₁^2+a₂^2) w) :
    (J : ℂ) • preparedP hw a₁ a₂ (boundVector hw hl hd a₁ a₂) =
      planarPrepared hw a₁ a₂ := by
  have hrC : (J : ℂ) * (physicalGapKernel lam d (a₁^2+a₂^2) w : ℂ) = 1 := by
    exact_mod_cast hroot.symm
  unfold preparedP boundVector
  rw [InnerProductSpace.rankOne_apply,exact_planar_resolvent_kernel hl hd hw a₁ a₂,
    smul_smul,hrC,one_smul]

noncomputable def preparedWeight {w lam d : ℝ} (hw : 0 < w)
    (hl : 0 < lam) (hd : 0 < d) (a₁ a₂ : ℝ) : ℝ :=
  (inner ℂ (normalizedBound hw hl hd a₁ a₂)
    (preparedP hw a₁ a₂ (normalizedBound hw hl hd a₁ a₂))).re

theorem projection_expectation (Ω ψ : PlanarL2) :
    (inner ℂ ψ (InnerProductSpace.rankOne ℂ Ω Ω ψ)).re = ‖inner ℂ Ω ψ‖^2 := by
  rw [InnerProductSpace.inner_right_rankOne_apply, ← inner_conj_symm (𝕜 := ℂ) ψ Ω,
    ← Complex.normSq_eq_norm_sq]
  let z := inner ℂ Ω ψ
  change (star z * z).re = Complex.normSq z
  have he : star z * z = (Complex.normSq z : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    rfl
  rw [he,Complex.ofReal_re]

theorem preparedWeight_formula {w lam d : ℝ} (hw : 0 < w)
    (hl : 0 < lam) (hd : 0 < d) (a₁ a₂ : ℝ) :
    preparedWeight hw hl hd a₁ a₂ =
      (physicalGapKernel lam d (a₁^2+a₂^2) w)^2 / ‖boundVector hw hl hd a₁ a₂‖^2 := by
  let Ω := planarPrepared hw a₁ a₂
  let r := boundVector hw hl hd a₁ a₂
  let F := physicalGapKernel lam d (a₁^2+a₂^2) w
  have hF : 0 < F := physicalGapKernel_pos hl hd (by positivity)
  have hr := norm_pos_iff.mpr (boundVector_nonzero hw hl hd a₁ a₂)
  have hI : inner ℂ Ω r = (F : ℂ) := exact_planar_resolvent_kernel hl hd hw a₁ a₂
  unfold preparedWeight preparedP
  rw [projection_expectation]
  change ‖inner ℂ Ω (((‖r‖⁻¹ : ℝ) : ℂ) • r)‖^2 = F^2/‖r‖^2
  rw [inner_smul_right,hI,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 hr.le),Real.norm_of_nonneg hF.le, mul_pow, inv_pow, div_eq_mul_inv]
  ring

theorem preparedWeight_strict {w lam d : ℝ} (hw : 0 < w)
    (hl : 0 < lam) (hd : 0 < d) (a₁ a₂ : ℝ) :
    0 < preparedWeight hw hl hd a₁ a₂ ∧ preparedWeight hw hl hd a₁ a₂ < 1 := by
  let Ω := planarPrepared hw a₁ a₂
  let r := boundVector hw hl hd a₁ a₂
  let F := physicalGapKernel lam d (a₁^2+a₂^2) w
  have hF : 0 < F := physicalGapKernel_pos hl hd (by positivity)
  have hr := norm_pos_iff.mpr (boundVector_nonzero hw hl hd a₁ a₂)
  have hO : ‖Ω‖^2 = 1 := canonical_preparation_normalized hw a₁ a₂
  have hI : inner ℂ Ω r = (F : ℂ) := exact_planar_resolvent_kernel hl hd hw a₁ a₂
  have hI' : inner ℂ r Ω = (F : ℂ) := by rw [← inner_conj_symm (𝕜 := ℂ) r Ω,hI]; simp
  have hneq : r ≠ (F : ℂ) • Ω :=
    planarResolvent_not_real_multiple hl hd (planarPrepared_nonzero hw a₁ a₂)
  have hp : 0 < ‖r - (F : ℂ) • Ω‖^2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.mpr hneq))
  have he : ‖r - (F : ℂ) • Ω‖^2 = ‖r‖^2-F^2 := by
    rw [norm_sub_sq (𝕜 := ℂ),inner_smul_right,hI',norm_smul,Complex.norm_real,
      Real.norm_of_nonneg hF.le,mul_pow,hO,mul_one]
    simp only [← Complex.ofReal_mul,RCLike.re_eq_complex_re,Complex.ofReal_re]
    ring
  rw [he] at hp
  rw [preparedWeight_formula]
  exact ⟨div_pos (sq_pos_of_pos hF) (sq_pos_of_pos hr),
    (div_lt_one (sq_pos_of_pos hr)).2 (sub_pos.1 hp)⟩

noncomputable def physicalGapBranch {lam w : ℝ} (hl : 0 < lam) (a₁ a₂ J : ℝ) : ℝ :=
  spectralBranch lam (a₁^2+a₂^2) w hl (by positivity) J

theorem physicalGapBranch_spec {lam w J : ℝ} (hl : 0 < lam) (hJ : 0 < J) (a₁ a₂ : ℝ) :
    0 < physicalGapBranch (w := w) hl a₁ a₂ J ∧
    1 = J * physicalGapKernel lam (physicalGapBranch (w := w) hl a₁ a₂ J) (a₁^2+a₂^2) w :=
  spectralBranch_spec hl (by positivity) hJ

theorem gap_J_derivative_is_prepared_weight {w lam J : ℝ}
    (hw : 0 < w) (hl : 0 < lam) (hJ : 0 < J) (a₁ a₂ : ℝ) :
    HasDerivAt (physicalGapBranch (w := w) hl a₁ a₂)
      (preparedWeight hw hl (physicalGapBranch_spec (w := w) hl hJ a₁ a₂).1 a₁ a₂) J := by
  let d := physicalGapBranch (w := w) hl a₁ a₂ J
  have hs := physicalGapBranch_spec (w := w) hl hJ a₁ a₂
  have hd : 0 < d := hs.1
  let r := boundVector hw hl hd a₁ a₂
  let F := physicalGapKernel lam d (a₁^2+a₂^2) w
  have hF : F = J⁻¹ := by
    apply mul_left_cancel₀ hJ.ne'
    rw [mul_inv_cancel₀ hJ.ne']
    exact hs.2.symm
  have hneg : -‖r‖^2 < 0 := neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.2 (boundVector_nonzero hw hl hd a₁ a₂)))
  have hD := spectralBranch_hasDerivAt hl (by positivity : 0 ≤ a₁^2+a₂^2) hJ hneg
    (exact_gap_derivative_is_resolvent_norm hw hl hd a₁ a₂)
  apply hD.congr_deriv
  change 1/(J^2*(-(-‖r‖^2))) = preparedWeight hw hl hd a₁ a₂
  rw [preparedWeight_formula,neg_neg]
  change 1/(J^2*‖r‖^2) = F^2/‖r‖^2
  rw [hF,div_eq_mul_inv,div_eq_mul_inv,inv_pow,mul_inv,one_mul]

/-- The positive weight belongs to the normalized physical eigenstate,
not to the threshold offset. For fixed reference energy and slip the
threshold has slope 1, the absolute eigenvalue has slope 1−weight,
and the level measured relative to threshold has slope −weight. -/
theorem physical_energy_J_derivatives {w lam J : ℝ}
    (hw : 0 < w) (hl : 0 < lam) (hJ : 0 < J) (a₁ a₂ E₀ : ℝ) :
    let δ := physicalGapBranch (w := w) hl a₁ a₂
    let ρ := preparedWeight hw hl (physicalGapBranch_spec (w := w) hl hJ a₁ a₂).1 a₁ a₂
    (0 < ρ ∧ ρ < 1) ∧
    (HasDerivAt (fun j : ℝ => E₀+j) 1 J) ∧
    (HasDerivAt (fun j => E₀+j-δ j) (1-ρ) J) ∧
    (HasDerivAt (fun j => (E₀+j-δ j)-(E₀+j)) (-ρ) J) ∧
    (0 < 1-ρ ∧ -ρ < 0) := by
  let δ := physicalGapBranch (w := w) hl a₁ a₂
  let ρ := preparedWeight hw hl (physicalGapBranch_spec (w := w) hl hJ a₁ a₂).1 a₁ a₂
  have hδ : HasDerivAt δ ρ J := gap_J_derivative_is_prepared_weight hw hl hJ a₁ a₂
  have hT : HasDerivAt (fun j : ℝ => E₀+j) 1 J := by
    simpa using (hasDerivAt_id J).const_add E₀
  have hρ : 0 < ρ ∧ ρ < 1 := preparedWeight_strict hw hl _ a₁ a₂
  refine ⟨hρ,hT,hT.sub hδ,?_,sub_pos.2 hρ.2,neg_lt_zero.2 hρ.1⟩
  convert (hT.sub hδ).sub hT using 1; ring

end SAQG.Foundation.PreparedWork
