import Release.IncomingProfileSquareIntegrable
import Release.ActualInverseMoments
import Release.MixedKernelLog
import Mathlib.MeasureTheory.Function.L2Space

/-! Source-exact graviton and scalar incident L² shapes measured from
the same clamped preparation. The source specifies their modulus squares,
so the real nonnegative phase convention is allowed here. -/
namespace SAQG.Release.ActualIncomingProfiles
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.ProfileThreshold SAQG.Release.ActualInverseMoments
open SAQG.Release.IncomingProfileSquareIntegrable
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1100000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_profile_sq_integrable (S : SpectralPort ι) (M x a b δ : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let P := normalizedActualClamped Q
    IntegrableOn (fun s => spacelikeH P s ^ 2) (Ici 0) := by
  intro Q P
  let F := MixedInverse.physicalInertia Q M
  have hF : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ
    hM hx ha hb hδ hg).1
  have hQ : Q.mu univ≠0 := by
    intro h0
    unfold F MixedInverse.physicalInertia at hF
    simp [Measure.real_def,h0] at hF
  haveI : IsFiniteMeasure Q.mu := Q.finite
  haveI : IsProbabilityMeasure P := normalized_actual_clamped_probability Q hQ
  have hMass : 0<Q.mu.real univ := ENNReal.toReal_pos hQ (measure_ne_top _ _)
  have hP : ∀ᵐ t ∂P, Q.minGap≤t := Measure.ae_smul_measure Q.gap _
  have hK : Tendsto (fun s => pairKernelZ S.dynamics M x a b s/Real.log s)
      atTop (𝓝 (M*a*b/(16*Real.pi^2))) := by
    simpa only [div_one] using MixedKernelLog.physical_pair_log_coefficient_scaled
      S M x a b δ 1 hM.le hx ha.le hb.le hδ hg zero_lt_one
  apply profile_sq_integrable_of_log F _ _ _ hF
    (actual_spacelikeH_continuous P Q.minGap Q.gap_pos hP) hK
  intro s hs
  rw [actual_spacelikeH_eq_average P Q.minGap s Q.gap_pos hs.le hP]
  unfold P normalizedActualClamped
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    pairKernel_single_shear_measure S M x a b δ s hx hδ hg hs.le]
  change F*s*((Q.mu.real univ)⁻¹*Q.response s)=s*(M/(32*Real.pi^2))*Q.response s
  unfold F MixedInverse.physicalInertia
  field_simp [Real.pi_ne_zero,hMass.ne'] <;> ring

theorem gravWeight_integrable (F : ℝ) (H : ℝ→ℝ)
    (hH : IntegrableOn (fun s => H s^2) (Ici 0)) :
    IntegrableOn (gravWeight F H) (Ici 0) :=
  hH.const_mul _

theorem scalarWeight_integrable (b F : ℝ) (H : ℝ→ℝ)
    (hb : 0≤b) (hF : 0<F) (hH : Measurable H)
    (hHI : IntegrableOn (fun s => H s^2) (Ici 0)) :
    IntegrableOn (scalarWeight b F H) (Ici 0) := by
  apply (hHI.const_mul ((1920*Real.pi^2*F)⁻¹)).mono'
  · exact (show Measurable (scalarWeight b F H) from by unfold scalarWeight; fun_prop).aestronglyMeasurable
  · apply (ae_restrict_iff' measurableSet_Ici).2
    filter_upwards with s hs
    rcases eq_or_lt_of_le (mem_Ici.mp hs) with h|h
    · have h₀ : s=0 := h.symm
      simp [h₀,scalarWeight,max_eq_right (neg_nonpos.mpr hb)] <;> positivity
    rw [scalarWeight_rev_profiles b F H h]
    have hp : 0≤max (1-b/s) 0 := le_max_right _ _
    have hq : max (1-b/s) 0≤1 :=
      max_le (by linarith [div_nonneg hb h.le]) zero_le_one
    have hr : (max (1-b/s) 0)^((5:ℝ)/2)≤1 := by
      simpa using Real.rpow_le_rpow hp hq (show (0:ℝ)≤5/2 by norm_num)
    have hd : 0<1920*Real.pi^2*F := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      (max (1-b/s) 0)^((5:ℝ)/2)*H s^2/(1920*Real.pi^2*F) ≤
          H s^2/(1920*Real.pi^2*F) := by
        apply div_le_div_of_nonneg_right _ hd.le
        exact mul_le_of_le_one_left (sq_nonneg _) hr
      _ = _ := by rw [div_eq_mul_inv,mul_comm]

def canonicalAmplitude (w : ℝ→ℝ) (s : ℝ) : ℂ := ((Real.sqrt (w s):ℝ):ℂ)

theorem canonicalAmplitude_l2 (σ : Measure ℝ) (w : ℝ→ℝ)
    (hm : Measurable w) (hI : Integrable w σ) (hw : ∀ᵐ s ∂σ, 0≤w s) :
    ∃ v : Lp ℂ 2 σ, v =ᵐ[σ] canonicalAmplitude w ∧
      (fun s => ‖v s‖^2) =ᵐ[σ] w := by
  have hme : Measurable (canonicalAmplitude w) := by unfold canonicalAmplitude; fun_prop
  have hn : (fun s => ‖canonicalAmplitude w s‖^2)=ᵐ[σ] w := by
    filter_upwards [hw] with s hs
    simp [canonicalAmplitude,Real.sq_sqrt hs,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hp := (memLp_two_iff_integrable_sq_norm hme.aestronglyMeasurable).2 (hI.congr hn.symm)
  refine ⟨hp.toLp _,hp.coeFn_toLp,?_⟩
  filter_upwards [hp.coeFn_toLp,hn] with s hs hn
  rw [hs,hn]

#print axioms actual_profile_sq_integrable
#print axioms scalarWeight_integrable
#print axioms canonicalAmplitude_l2
end
end SAQG.Release.ActualIncomingProfiles
