import Release.ReleasedAnalyticIdentity

/-! The real subthreshold axis is interior to a holomorphic region
of the actual clamped response. No continuation through a spectral
support interval is used. -/
namespace SAQG.Release.ClampedGapAnalytic
open MeasureTheory Set Filter SAQG.Full.Dynamics SAQG.Release.MeasuredTimelike
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 750000

private theorem gap_resolvent_eq (z : ℂ) (y : ℝ) :
    resolvent (-z) y = ((y:ℂ)+z)⁻¹ := by
  unfold resolvent
  rw [Ring.inverse_eq_inv']
  change ((y:ℂ)- -z)⁻¹ = _
  rw [sub_neg_eq_add]

private theorem reflected_outside_true_support (Q : PositiveShearMeasure) (a : ℝ)
    (hQ : ∀ᵐ y ∂Q.mu, a≤y) {z : ℂ} (hz : -a<z.re) :
    -z ∉ (algebraMap ℝ ℂ) '' Q.mu.support := by
  rintro ⟨y,hy,he⟩
  have hSup : Q.mu.support ⊆ Ici a := Measure.support_subset_of_isClosed isClosed_Ici hQ
  change (y:ℂ) = -z at he
  have h := congrArg Complex.re he
  simp only [Complex.ofReal_re,Complex.neg_re] at h
  have hyA : a≤y := hSup hy
  linarith

private theorem clamped_gap_factor (Q : PositiveShearMeasure) (M a : ℝ)
    (hQ : ∀ᵐ y ∂Q.mu, a≤y) {z : ℂ} (hz : -a<z.re) :
    clampedComplex Q M z =
      ((M/(32*Real.pi^2):ℝ):ℂ)*z*((Q.mu.real univ:ℂ)-z*resolventTransform Q.mu (-z)) := by
  have hfin := Q.finite
  have hOutside := reflected_outside_true_support Q a hQ hz
  have hR : Integrable (fun y : ℝ => ((y:ℂ)+z)⁻¹) Q.mu :=
    (integrable_resolvent (A:=ℂ) (μ:=Q.mu) hOutside).congr (ae_of_all _ (gap_resolvent_eq z))
  have hIR : resolventTransform Q.mu (-z) = ∫ y : ℝ, ((y:ℂ)+z)⁻¹ ∂Q.mu := by
    rw [resolventTransform_apply]
    exact integral_congr_ae (ae_of_all _ (gap_resolvent_eq z))
  have hJ : (∫ y : ℝ, (y:ℂ)/((y:ℂ)+z) ∂Q.mu) =
      (Q.mu.real univ:ℂ)-z*resolventTransform Q.mu (-z) := by
    calc
      _ = ∫ y : ℝ, 1-z*((y:ℂ)+z)⁻¹ ∂Q.mu := by
        apply integral_congr_ae
        filter_upwards [hQ] with y hy
        have hne : (y:ℂ)+z≠0 := by
          intro h0
          have h1 := congrArg Complex.re h0
          simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at h1
          linarith
        field_simp [hne]
        ring
      _ = _ := by
        rw [integral_sub (integrable_const 1) (hR.const_mul z),integral_const,
          Complex.real_smul,mul_one,integral_const_mul,hIR]
  unfold clampedComplex
  rw [integral_const_mul,hJ,mul_assoc]

/-- Actual clamped kernel holomorphy across the real gap, including
every real -s with s below the genuine positive support. -/
theorem clampedComplex_analytic_on_true_gap (Q : PositiveShearMeasure) (M a : ℝ)
    (hQ : ∀ᵐ y ∂Q.mu, a≤y) :
    AnalyticOn ℂ (clampedComplex Q M) {z : ℂ | -a<z.re} := by
  have hfin := Q.finite
  have hR : AnalyticOn ℂ (fun z => resolventTransform Q.mu (-z)) {z : ℂ | -a<z.re} :=
    (analyticOn_resolventTransform (μ:=Q.mu) (𝕜:=ℝ)).comp analyticOn_id.neg
      (fun _ hz => reflected_outside_true_support Q a hQ hz)
  exact ((analyticOn_const.mul analyticOn_id).mul (analyticOn_const.sub (analyticOn_id.mul hR))).congr
    (fun _ hz => clamped_gap_factor Q M a hQ hz)

#print axioms clampedComplex_analytic_on_true_gap

end
end SAQG.Release.ClampedGapAnalytic
