import Dynamics.OrderRegularPart
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! §20, 5987–5992: a universal logarithmic displacement correction
cancels only its common z-dependence. The protected pole does not
fix a difference of independently chosen finite matching scales.
Existence of this correction for the actual full quantum apparatus
is deliberately not inferred from the gapped Gaussian response. -/
noncomputable section
open Set Filter Topology SAQG.Quantum
open SAQG.Full.Dynamics.ComplianceCone
namespace SAQG.Full.Dynamics

def withSoftMatchingLog (D : ℝ→ℝ) (c μ z : ℝ) : ℝ := D z+c*Real.log (z/μ)

theorem common_soft_log_scale_difference (D E : ℝ→ℝ) (c μA μB z : ℝ)
    (hA : 0<μA) (hB : 0<μB) (hz : 0<z) :
    withSoftMatchingLog D c μA z-withSoftMatchingLog E c μB z =
      (D z-E z)+c*(Real.log μB-Real.log μA) := by
  unfold withSoftMatchingLog
  rw [Real.log_div hz.ne' hA.ne',Real.log_div hz.ne' hB.ne']
  ring

theorem same_soft_matching_scale_cancels (D E : ℝ→ℝ) (c μ z : ℝ)
    (hμ : 0<μ) (hz : 0<z) :
    withSoftMatchingLog D c μ z-withSoftMatchingLog E c μ z = D z-E z := by
  rw [common_soft_log_scale_difference D E c μ μ z hμ hμ hz,sub_self,mul_zero,add_zero]

theorem protected_residue_under_soft_matching_log (D : ℝ→ℝ) (c μ R : ℝ)
    (hμ : 0<μ) (hD : Tendsto (fun z => z*D z) (𝓝[>] (0:ℝ)) (𝓝 R)) :
    Tendsto (fun z => z*withSoftMatchingLog D c μ z) (𝓝[>] (0:ℝ)) (𝓝 R) := by
  have hlog : Tendsto (fun z : ℝ => Real.log z*z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero (r:=1) zero_lt_one
  have hz : Tendsto (fun z : ℝ => z) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hC : Tendsto (fun z : ℝ => Real.log μ*z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=Real.log μ)).mul hz
  have hCor : Tendsto (fun z : ℝ => c*(Real.log z*z-Real.log μ*z)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [sub_self,mul_zero] using
      (tendsto_const_nhds (x:=c)).mul (hlog.sub hC)
  have H : Tendsto (fun z : ℝ => z*D z+c*(Real.log z*z-Real.log μ*z))
      (𝓝[>] (0:ℝ)) (𝓝 R) := by simpa only [add_zero] using hD.add hCor
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : 0<z := hz
  unfold withSoftMatchingLog
  rw [Real.log_div hz'.ne' hμ.ne']
  ring

theorem matched_soft_regular_part_with_scale_difference (D E : ℝ→ℝ) (c μA μB L : ℝ)
    (hA : 0<μA) (hB : 0<μB) (hG : Tendsto (fun z => D z-E z) (𝓝[>] (0:ℝ)) (𝓝 L)) :
    Tendsto (fun z => withSoftMatchingLog D c μA z-withSoftMatchingLog E c μB z)
      (𝓝[>] (0:ℝ)) (𝓝 (L+c*(Real.log μB-Real.log μA))) := by
  have H : Tendsto (fun z => D z-E z+c*(Real.log μB-Real.log μA))
      (𝓝[>] (0:ℝ)) (𝓝 (L+c*(Real.log μB-Real.log μA))) := hG.add tendsto_const_nhds
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (common_soft_log_scale_difference D E c μA μB z hA hB hz).symm

theorem arbitrary_finite_matching_shift (μA c Δ : ℝ) (hA : 0<μA) (hc : c≠0) :
    ∃ μB>0, c*(Real.log μB-Real.log μA)=Δ := by
  let μB := μA*Real.exp (Δ/c)
  have hB : 0<μB := mul_pos hA (Real.exp_pos _)
  refine ⟨μB,hB,?_⟩
  unfold μB
  rw [Real.log_mul hA.ne' (Real.exp_pos _).ne',Real.log_exp]
  field_simp [hc] <;> ring

theorem actual_moving_rigid_regular_comparison_with_soft_log
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SpectralPort ι)
    (M x a b d c μA μB : ℝ) (hM : 0<M) (hx : 0<x) (ha : 0<a) (hb : 0<b)
    (hd : 0<d) (hg : ∀ i, d ≤ S.mass i^2) (hs : baseVisibleSpread S)
    (hA : 0<μA) (hB : 0<μB) :
    let F := M*guideWorkJ S.dynamics x a b/(4*Real.pi)
    ∃! r : ℝ, x+guideF S.dynamics 0<r ∧ rectangleCompliance a b r=8*Real.pi*guideWorkJ S.dynamics x a b ∧
      Tendsto (fun z =>
        withSoftMatchingLog (fun w => (complianceExposureKernel S M x a b w)⁻¹) c μA z -
        withSoftMatchingLog (fun w => (bareMatchedRigidResponse M a b r w)⁻¹) c μB z)
        (𝓝[>] (0:ℝ))
        (𝓝 ((measuredNuCoefficient S M x a b d hd hg 1-matchedRigidCoefficient M a b r 1)/F^2 +
          c*(Real.log μB-Real.log μA))) := by
  intro F
  obtain ⟨r,⟨hr,hR,hGauss⟩,_⟩ :=
    actual_compliance_rigid_regular_difference S M x a b d hM hx ha hb hd hg hs
  obtain ⟨r₀,_,hU⟩ := real_measured_unique_rigid_control S.dynamics x a b d hx ha hb hd
    (S.dynamics_gap d hg) (measuredSpread_implies_visible_levels S hs)
  refine ⟨r,⟨hr,hR,?_⟩,fun t ht => (hU t ⟨ht.1,ht.2.1⟩).trans (hU r ⟨hr,hR⟩).symm⟩
  exact matched_soft_regular_part_with_scale_difference _ _ c μA μB _ hA hB hGauss

#print axioms protected_residue_under_soft_matching_log
#print axioms arbitrary_finite_matching_shift
#print axioms actual_moving_rigid_regular_comparison_with_soft_log
end SAQG.Full.Dynamics
