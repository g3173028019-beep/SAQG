import Dynamics.DoubleArmQuietHessian
import Dynamics.DoubleArmCalibration

/-! Connect the measured derivatives of the exact conserved split to the
same tilted guide law, not to a fitted quadratic restoring term. -/
noncomputable section
open MeasureTheory Set Filter Topology
open SAQG.Full.Dynamics.ComplianceCone
namespace SAQG.Full.Dynamics.DoubleArm

theorem actual_matched_quiet_hessian_is_tilted_moment (P : GuideSupport) (X a b d : ℝ)
    (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d) (hg : ∀ k ∈ P.levels, d≤k.mass^2) :
    deriv (fun z => deriv (splitWork P X a b) z) 0/(2*guideWorkJ P X a b)=
      actualQuietFraction P X a b d hd hg := by
  rw [(actual_quiet_split_hessian P X a b d hX ha hb hd hg).deriv,
    (actual_guideWork_secondDeriv P X a b d hX ha hb hd hg).deriv]
  unfold actualQuietFraction quietGuideMoment moment
  rw [actual_quiet_tilt_expectation P X a b d hX ha hb hd hg]
  have eI : (∫ y, (y+X)⁻¹*guideRadius X y^2 ∂doubleGuideMeasure P a b d hd hg)=
      X^2*(∫ y, ((X+id y)^3)⁻¹ ∂doubleGuideMeasure P a b d hd hg) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [doubleGuideMeasure_gap P a b d hd hg] with y hy
    have h : 0<X+y := by linarith
    unfold guideRadius
    simp only [id_eq,add_comm y X]
    field_simp [h.ne']
  rw [eI]
  have hJ := quietGuideJ_positive P X a b d hX ha hb hd hg
  field_simp [hJ.ne',Real.pi_ne_zero]

/-- The B₀ input in the stated quadratic fluctuation scales the
same actual quiet coefficient, not another measured port. -/
theorem actual_quietQuadratic_matched_guide_fraction (P : GuideSupport) (X a b d : ℝ)
    (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d) (hg : ∀ k ∈ P.levels, d≤k.mass^2) :
    quietQuadratic P X a b d hd hg=guideWorkJ P X a b*actualQuietFraction P X a b d hd hg := by
  unfold actualQuietFraction quietQuadratic
  rw [actual_quiet_tilt_expectation P X a b d hX ha hb hd hg]
  have eI : (∫ y, splitEvenCoefficient X y ∂doubleGuideMeasure P a b d hd hg) =
      ∫ y, (y+X)⁻¹*guideRadius X y^2 ∂doubleGuideMeasure P a b d hd hg := by
    apply integral_congr_ae
    filter_upwards [doubleGuideMeasure_gap P a b d hd hg] with y hy
    have hp : 0<y+X := by linarith
    unfold splitEvenCoefficient guideRadius
    field_simp [hp.ne']
  rw [eI]
  have hJ := quietGuideJ_positive P X a b d hX ha hb hd hg
  field_simp [hJ.ne',Real.pi_ne_zero]

#print axioms actual_matched_quiet_hessian_is_tilted_moment
#print axioms actual_quietQuadratic_matched_guide_fraction
end SAQG.Full.Dynamics.DoubleArm
