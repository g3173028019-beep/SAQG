import Release.ActualIncomingProfiles
import Release.PrincipalValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The actual two incident weights have a common full complex lower lip
off the one scalar endpoint, using their locally Lipschitz density and
the true positive-spectrum profile. This preserves both the real PV term
and the signed absorptive part. -/
namespace SAQG.Release.ActualIncidentConversionLip
open Filter Set MeasureTheory SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.ActualInverseMoments SAQG.Release.ActualIncomingProfiles
open SAQG.Release.ProfileThreshold SAQG.Release.PrincipalValue
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 1600000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def incidentDensity (b F : ℝ) (H : ℝ→ℝ) : ℝ→ℝ :=
  (Ici (0:ℝ)).indicator (fun u => gravWeight F H u+scalarWeight b F H u)

theorem scalar_profile_c1_off_edge (b F s : ℝ) (H : ℝ→ℝ)
    (hF : 0<F) (hs : 0<s) (hsb : s≠b) (hH : ContDiffAt ℝ 1 H s) :
    ContDiffAt ℝ 1 (scalarWeight b F H) s := by
  rcases lt_or_gt_of_ne hsb with hlt | hgt
  · refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with t ht
    simp [scalarWeight,max_eq_right (sub_nonpos.mpr (mem_Iio.mp ht).le),Real.zero_rpow (by norm_num : (5:ℝ)/2≠0)]
  have hP : ContDiffAt ℝ 1 (fun y : ℝ => y^((5:ℝ)/2)) s :=
    Real.contDiffAt_rpow_const_of_ne hs.ne'
  have hA : ContDiffAt ℝ 1 (fun y : ℝ => (y-b)^((5:ℝ)/2)) s :=
    (Real.contDiffAt_rpow_const_of_ne (sub_pos.mpr hgt).ne').comp s
      (contDiffAt_id.sub contDiffAt_const)
  have hB : ContDiffAt ℝ 1 (fun y : ℝ => H y^2/(1920*Real.pi^2*F*y^((5:ℝ)/2))) s :=
    (hH.pow 2).div (contDiffAt_const.mul hP) (by positivity)
  refine (hA.mul hB).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hgt] with t ht
  simp [scalarWeight,max_eq_left (sub_nonneg.mpr (mem_Ioi.mp ht).le)]

theorem actual_incident_V_lower_lip (S : SpectralPort ι)
    (M x a b δ bφ s : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) (hbφ : 0≤bφ) (hs : 0<s) (hsφ : s≠bφ) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let P := normalizedActualClamped Q
    let H := spacelikeH P
    let w := incidentDensity bφ F H
    ∃ r>0, Tendsto (fun ε : ℝ => Boundary.stieltjes w s ε) (𝓝[>] (0:ℝ))
      (𝓝 ((principalValue w s r : ℂ) + ((Real.pi*(gravWeight F H s+scalarWeight bφ F H s):ℝ):ℂ)*Complex.I)) := by
  intro Q F P H w
  have hF : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ
    hM hx ha hb hδ hg).1
  have hQ : Q.mu univ≠0 := by
    intro h0
    unfold F MixedInverse.physicalInertia at hF
    simp [Measure.real_def,h0] at hF
  haveI : IsProbabilityMeasure P := normalized_actual_clamped_probability Q hQ
  have hP : ∀ᵐ t ∂P, Q.minGap ≤ t := Measure.ae_smul_measure Q.gap _
  have hH := actual_spacelikeH_analytic P Q.minGap s Q.gap_pos hs hP
  have hHm := (actual_spacelikeH_continuous P Q.minGap Q.gap_pos hP).measurable
  have hC : ContDiffAt ℝ 1 (fun u => gravWeight F H u+scalarWeight bφ F H u) s := by
    refine ContDiffAt.add ?_ (scalar_profile_c1_off_edge bφ F s H hF hs hsφ hH.contDiffAt)
    unfold gravWeight
    exact contDiffAt_const.mul (hH.contDiffAt.pow 2)
  have hwC : ContDiffAt ℝ 1 w s := by
    refine hC.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with u hu
    simp [w,incidentDensity,(mem_Ioi.mp hu).le]
  obtain ⟨L,U,hU,hLip⟩ := hwC.exists_lipschitzOnWith
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp hU
  have wLip : ∀ y, |y-s|<r → |w y-w s| ≤ (L:ℝ)*|y-s| := by
    intro y hy
    have hyU := hB (show y∈Metric.ball s r from by simpa [Metric.mem_ball,Real.dist_eq] using hy)
    have hsU := hB (Metric.mem_ball_self hr)
    simpa only [Real.dist_eq] using hLip.dist_le_mul y hyU s hsU
  have hwm : Measurable w := by
    unfold w incidentDensity gravWeight scalarWeight
    exact (by fun_prop : Measurable (fun u => (9/(960*Real.pi^2*F))*H u^2+
      (max (u-bφ) 0)^((5:ℝ)/2)*(H u^2/(1920*Real.pi^2*F*u^((5:ℝ)/2))))).indicator measurableSet_Ici
  have hi := actual_profile_sq_integrable S M x a b δ hM hx ha hb hδ hg
  have hwi : Integrable w := by
    rw [show w = (Ici (0:ℝ)).indicator (fun u => gravWeight F H u+scalarWeight bφ F H u) from rfl,
      integrable_indicator_iff measurableSet_Ici]
    exact (gravWeight_integrable F H hi).add (scalarWeight_integrable bφ F H hbφ hF hHm hi)
  have hweighted : Integrable (fun y : ℝ => w y/(1+|y|)) := by
    have hmpos : Measurable (fun y : ℝ => 1+|y|) := (continuous_const.add continuous_abs).measurable
    refine hwi.norm.mono' ((hwm.div hmpos).aestronglyMeasurable)
      (.of_forall fun y => ?_)
    rw [norm_div, Real.norm_eq_abs (1+|y|), abs_of_nonneg (by positivity)]
    exact div_le_self (norm_nonneg _) (by linarith [abs_nonneg y])
  refine ⟨r,hr,?_⟩
  simpa only [w,incidentDensity,Set.indicator_of_mem (show s∈Ici (0:ℝ) from hs.le)]
    using stieltjes_full_boundary w s r L hr L.coe_nonneg hwm wLip hweighted

#print axioms scalar_profile_c1_off_edge
#print axioms actual_incident_V_lower_lip
end
end SAQG.Release.ActualIncidentConversionLip
