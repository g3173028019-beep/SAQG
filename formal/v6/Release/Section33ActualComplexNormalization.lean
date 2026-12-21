import Release.Section33UnsubtractedUniqueness

/-! Exact original clamped normalization on the complex lower
half-plane. Uses the actual finite clamped shear measure and
no invented second normalized law. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
open Filter Set MeasureTheory Complex
open scoped ENNReal Topology
namespace SAQG.Release.Section33
open SAQG.Full.Dynamics SAQG.Release.MeasuredTimelike
open SAQG.Release.LogDispersion SAQG.Release.ActualInverseMoments

theorem original_actual_normalized_clamped_complex_U
    (Q : PositiveShearMeasure) (M : ℝ) (hM : 0<M) (hQ : Q.mu univ≠0)
    (z : ℂ) (hz : z.im<0) :
    (1-clampedComplex Q M z/((MixedInverse.physicalInertia Q M:ℝ):ℂ)/z)/z =
      signedComplexResolvent (normalizedActualClamped Q) (fun _=>1) z := by
  have : IsFiniteMeasure Q.mu := Q.finite
  have q0 : 0<Q.mu.real univ := ENNReal.toReal_pos hQ (measure_ne_top _ _)
  have z0 : z≠0 := by
    intro e
    rw [e,Complex.zero_im] at hz
    exact (lt_irrefl 0 hz)
  let c : ℂ := ((M/(32*Real.pi^2):ℝ):ℂ)
  have c0 : c≠0 := by
    dsimp [c]
    exact_mod_cast (div_pos hM (by positivity : 0<(32:ℝ)*Real.pi^2)).ne'
  have u0 : (Q.mu.real univ:ℂ)≠0 := by exact_mod_cast q0.ne'
  have H (y : ℝ) : 0<‖((y:ℂ)+z)‖ := by
    have J := Complex.abs_im_le_norm ((y:ℂ)+z)
    rw [Complex.add_im,Complex.ofReal_im,zero_add,abs_of_neg hz] at J
    exact (neg_pos.mpr hz).trans_le J
  have kI : Integrable (fun y : ℝ=>((y:ℂ)+z)⁻¹) Q.mu := by
    apply Integrable.of_bound (by
      exact ((Complex.continuous_ofReal.measurable.add_const z).inv).aestronglyMeasurable) (-z.im)⁻¹
    exact ae_of_all _ (fun y=>by
      rw [norm_inv]
      apply inv_anti₀ (neg_pos.mpr hz)
      simpa only [Complex.add_im,Complex.ofReal_im,zero_add,abs_of_neg hz] using
        Complex.abs_im_le_norm ((y:ℂ)+z))
  let U := ∫ y : ℝ,((y:ℂ)+z)⁻¹ ∂Q.mu
  have J : (∫ y : ℝ,(y:ℂ)/((y:ℂ)+z) ∂Q.mu)=(Q.mu.real univ:ℂ)-z*U := by
    calc
      _ = ∫ y : ℝ,1-z*((y:ℂ)+z)⁻¹ ∂Q.mu := by
        apply integral_congr_ae
        refine ae_of_all _ (fun y=>?_ )
        field_simp [(norm_pos_iff.mp (H y))]
        ring
      _ = _ := by
        rw [integral_sub (integrable_const _) (kI.const_mul z),integral_const,Complex.real_smul,mul_one,
          integral_const_mul]
  unfold signedComplexResolvent normalizedActualClamped
  simp only [Complex.ofReal_one,one_div,integral_smul_measure,ENNReal.toReal_inv,Complex.real_smul,
    Complex.ofReal_inv]
  change _=(Q.mu.real univ:ℂ)⁻¹*U
  unfold clampedComplex MixedInverse.physicalInertia
  rw [integral_const_mul,J]
  rw [Complex.ofReal_mul]
  change (1-(c*(z*((Q.mu.real univ:ℂ)-z*U)))/(c*(Q.mu.real univ:ℂ))/z)/z=
    (Q.mu.real univ:ℂ)⁻¹*U
  field_simp [c0,u0,z0]; ring

#print axioms original_actual_normalized_clamped_complex_U
end SAQG.Release.Section33
