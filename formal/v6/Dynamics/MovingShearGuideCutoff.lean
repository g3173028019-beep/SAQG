import Dynamics.Guide
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Exact finite-cutoff change of variables for the physical compliance
CDF. Useful for the original §30 comparison of UV moments; not a
formal shift of a common hard cutoff. -/
namespace SAQG.Full.Dynamics.MovingShearGuideCutoff
open MeasureTheory Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000

private theorem physicalGuide_strict (P : Support ℝ) (δ : ℝ) (hd : 0<δ)
    (hg : ∀ j∈P.levels, δ≤j.mass^2) : StrictMonoOn (guideF P) (Ici 0) := by
  have hC : ContinuousOn (guideF P) (Ici 0) :=
    fun x hx => (derivative_guide_f P x δ hx hd hg).continuousAt.continuousWithinAt
  apply strictMonoOn_of_deriv_pos (convex_Ici _) hC
  intro x hx
  have hx' := interior_subset hx
  rw [(derivative_guide_f P x δ hx' hd hg).deriv]
  exact (by norm_num : (0:ℝ)<1).trans_le (guide_derivative_signs P x δ hx' hd hg).1

theorem original_guide_image_open_cutoff (P : Support ℝ) (δ R : ℝ) (hd : 0<δ)
    (hR : 0<R) (hg : ∀ j∈P.levels, δ≤j.mass^2) :
    guideF P '' Ioo (0:ℝ) R=Ioo (guideF P 0) (guideF P R) := by
  have hS := physicalGuide_strict P δ hd hg
  have hC : ContinuousOn (guideF P) (Icc 0 R) := fun x hx =>
    (derivative_guide_f P x δ hx.1 hd hg).continuousAt.continuousWithinAt
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hS (show (0:ℝ)∈Ici 0 from mem_Ici.mpr le_rfl) hx.1.le hx.1, hS hx.1.le hR.le hx.2⟩
  · intro hy
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc hR.le hC (Ioo_subset_Icc_self hy)
    refine ⟨x,⟨?_,?_⟩,he⟩
    · apply hx.1.lt_of_ne
      intro hz
      rw [← hz] at he
      exact hy.1.ne he
    · apply hx.2.lt_of_ne
      intro hz
      rw [hz] at he
      exact hy.2.ne he.symm

/-- On a true common squared-momentum cutoff, the already-established
guide CDF is precisely the Jacobian that must appear in the optical UV
logarithm. The identity holds for any test function and finite R. -/
theorem original_compliance_cdf_finite_jacobian (P : Support ℝ) (δ R : ℝ)
    (hd : 0<δ) (hR : 0<R) (hg : ∀ j∈P.levels, δ≤j.mass^2) (w : ℝ → ℝ) :
    (∫ y in Ioo (guideF P 0) (guideF P R), guideCDF P δ hd hg y*w y) =
       ∫ l in Ioo (0:ℝ) R, w (guideF P l) := by
  have sub : Ioo (0:ℝ) R⊆Ici 0 := fun _ hx=>hx.1.le
  have hinj : InjOn (guideF P) (Ioo (0:ℝ) R) :=
    ((physicalGuide_strict P δ hd hg).mono sub).injOn
  let D := fun l => guideMom P l 2/(guideMom P l 1)^2
  have hD (l : ℝ) (hl : l ∈ Ioo (0:ℝ) R) :
      HasDerivWithinAt (guideF P) (D l) (Ioo 0 R) l :=
    (derivative_guide_f P l δ hl.1.le hd hg).hasDerivWithinAt
  have H := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hD hinj
    (fun y => guideCDF P δ hd hg y*w y)
  rw [original_guide_image_open_cutoff P δ R hd hR hg] at H
  rw [H]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro l hl
  have hP : 0<D l := (by norm_num : (0:ℝ)<1).trans_le
    (guide_derivative_signs P l δ hl.1.le hd hg).1
  have hC : guideCDF P δ hd hg (guideF P l)=(D l)⁻¹ :=
    guideCDF_eval P δ l hd hg hl.1.le
  change |D l| • (guideCDF P δ hd hg (guideF P l)*w (guideF P l))=w (guideF P l)
  rw [hC,abs_of_pos hP,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hP.ne',one_mul]

theorem original_compliance_cdf_cutoff_length (P : Support ℝ) (δ R : ℝ)
    (hd : 0<δ) (hR : 0<R) (hg : ∀ j∈P.levels, δ≤j.mass^2) :
    (∫ y in Ioo (guideF P 0) (guideF P R), guideCDF P δ hd hg y)=R := by
  have H := original_compliance_cdf_finite_jacobian P δ R hd hR hg (fun _ => (1:ℝ))
  simp only [mul_one,setIntegral_const,smul_eq_mul,mul_one] at H
  rw [Measure.real,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hR.le] at H
  exact H

#print axioms original_guide_image_open_cutoff
#print axioms original_compliance_cdf_finite_jacobian
#print axioms original_compliance_cdf_cutoff_length
end
end SAQG.Full.Dynamics.MovingShearGuideCutoff
