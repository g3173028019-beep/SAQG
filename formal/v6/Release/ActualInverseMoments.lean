import Release.ActualReleasedSpectrumDensity
import Release.InverseMoments

/-! The first two inverse moments of the same unique actual released
measure, in terms of the original physically normalized clamped law. -/
namespace SAQG.Release.ActualInverseMoments
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.MeasuredTimelike SAQG.Release.ReleasedAnalyticIdentity
open SAQG.Release.ReleasedMeasureUnique SAQG.Release.ReleasedBelowFirstThreshold
open SAQG.Release.InverseMoments
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000

def normalizedActualClamped (Q : PositiveShearMeasure) : Measure ℝ :=
  (Q.mu univ)⁻¹ • Q.mu

theorem normalized_actual_clamped_probability (Q : PositiveShearMeasure)
    (hQ : Q.mu univ ≠ 0) : IsProbabilityMeasure (normalizedActualClamped Q) := by
  haveI : IsFiniteMeasure Q.mu := Q.finite
  constructor
  change (((Q.mu univ)⁻¹ • Q.mu) univ) = 1
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hQ (measure_ne_top _ _)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem inverse_moments_of_every_actual_retarded_presentation (S : SpectralPort ι)
    (M x a b δ : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) (N : Measure ℝ) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := MixedInverse.physicalInertia Q M
    let P := normalizedActualClamped Q
    RetardedPresentation Q M F N →
    Integrable (kernel 0 0) N ∧ moment N 0 0=moment P 0 0/F ∧
    Integrable (kernel 1 0) N ∧ moment N 1 0=(moment P 1 0-(moment P 0 0)^2)/F := by
  intro Q F P hRet
  have hF : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hd hg).1
  have hQ : Q.mu univ≠0 := by
    intro h0
    unfold F MixedInverse.physicalInertia at hF
    simp [Measure.real_def,h0] at hF
  haveI : IsFiniteMeasure Q.mu := Q.finite
  haveI : IsProbabilityMeasure P := normalized_actual_clamped_probability Q hQ
  have hMass : 0<Q.mu.real univ :=
    ENNReal.toReal_pos hQ (measure_ne_top _ _)
  have hP : ∀ᵐ y ∂P, Q.minGap≤y := by
    unfold P normalizedActualClamped
    exact Measure.ae_smul_measure Q.gap _
  have hN : ∀ᵐ y ∂N, 0<y := by
    have hmin := actual_released_support_true_threshold S M x a b δ hM hx ha hb hd hg N hRet
    have hfirst : 0<LowestLoadedRayleigh.lowest S x := by
      rw [LowestLoadedRayleigh.lowest_eq S x hx]
      exact (loadedPort S x hx).positive _
    exact hmin.mono (fun _ ht => (by positivity : 0<4*LowestLoadedRayleigh.lowest S x).trans_le ht)
  have hK (z : ℝ) (hz : 0<z) : F*z*clampedReal P z=pairKernelZ S.dynamics M x a b z := by
    unfold clampedReal P normalizedActualClamped
    rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
      pairKernel_single_shear_measure S M x a b δ z hx hd hg hz.le]
    change F*z*((Q.mu.real univ)⁻¹*Q.response z)=z*(M/(32*Real.pi^2))*Q.response z
    unfold F MixedInverse.physicalInertia
    field_simp [Real.pi_ne_zero,hMass.ne'] <;> ring
  have hI (z : ℝ) (hz : 0<z) : Integrable (kernel 0 z) N := by
    have hzD : (z:ℂ) ∈ retardedDomain := Or.inl (by simpa using hz)
    have I := (hRet.2 (z:ℂ) hzD).1
    apply (Complex.reCLM.integrable_comp I).congr
    exact ae_of_all _ (fun t => by
      simp only [kernel,pow_zero,one_mul,Complex.reCLM_apply,← Complex.ofReal_add,
        ← Complex.ofReal_inv,Complex.ofReal_re])
  refine released_inverse_moments P N Q.minGap F Q.gap_pos hF hP hN hI ?_
  intro z hz
  have hzD : (z:ℂ) ∈ retardedDomain := Or.inl (by simpa using hz)
  obtain ⟨hInt,hEq⟩ := hRet.2 (z:ℂ) hzD
  have hC : clampedComplex Q M z = (pairKernelZ S.dynamics M x a b z:ℂ) :=
    actual_clampedComplex_euclidean S M x a b δ z hx hd hg hz.le
  rw [hC,← hK z hz] at hEq
  have HE := congrArg Complex.re hEq
  have hRe := Complex.reCLM.integral_comp_comm hInt
  change (∫ y : ℝ, (((y:ℂ)+(z:ℂ))⁻¹).re ∂N) =
    (∫ y : ℝ, ((y:ℂ)+(z:ℂ))⁻¹ ∂N).re at hRe
  rw [Complex.add_re, ← hRe] at HE
  simpa only [moment,kernel,pow_zero,one_mul,← Complex.ofReal_add,← Complex.ofReal_mul,
    ← Complex.ofReal_inv,Complex.ofReal_re] using HE

#print axioms normalized_actual_clamped_probability
#print axioms inverse_moments_of_every_actual_retarded_presentation
end
end SAQG.Release.ActualInverseMoments
