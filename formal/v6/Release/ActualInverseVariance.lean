import Release.ActualInverseMoments
import Release.MeasuredContinuumPositive

/-! The same inverse-moment variance is strictly positive for the actual
continuum, not merely nonnegative or inferred from formal two-level sums. -/
namespace SAQG.Release.ActualInverseVariance
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.MeasuredContinuumPositive SAQG.Release.MeasuredTimelike
open SAQG.Release.ReleasedMeasureUnique SAQG.Release.ActualInverseMoments
open SAQG.Release.InverseMoments
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 900000

theorem inverse_variance_pos_on_two_intervals (P : Measure ℝ) [IsProbabilityMeasure P]
    (a l r u v : ℝ) (ha : 0<a) (hGap : ∀ᵐ t ∂P, a≤t)
    (h1 : 0<P (Ioo l r)) (h2 : 0<P (Ioo u v)) (hSep : r≤u) :
    0<moment P 1 0-(moment P 0 0)^2 := by
  let I := moment P 0 0
  have hI1 : Integrable (fun t : ℝ => t⁻¹) P := by
    apply Integrable.of_bound (by fun_prop) a⁻¹
    filter_upwards [hGap] with t ht
    rw [Real.norm_of_nonneg (inv_nonneg.2 (ha.le.trans ht))]
    exact inv_anti₀ ha ht
  have hI2 : Integrable (fun t : ℝ => (t⁻¹)^2) P := by
    apply Integrable.of_bound (by fun_prop) (a⁻¹^2)
    filter_upwards [hGap] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (inv_nonneg.2 (ha.le.trans ht)) (inv_anti₀ ha ht) _
  have hI : (∫ t : ℝ, t⁻¹ ∂P)=I := by simp [I,moment,kernel]
  have hJ : (∫ t : ℝ, (t⁻¹)^2 ∂P)=moment P 1 0 := by
    unfold moment kernel
    simp only [pow_one,add_zero,← pow_two,inv_pow]
  have et : (fun t : ℝ => (t⁻¹-I)^2) = (fun t : ℝ => (t⁻¹)^2-2*I*t⁻¹+I^2) := by
    funext t
    ring
  have hG := hI2.sub (hI1.const_mul (2*I)) |>.add (integrable_const (I^2))
  have hF : Integrable (fun t : ℝ => (t⁻¹-I)^2) P := by
    rw [et]
    exact hG
  have hEq : (∫ t : ℝ, (t⁻¹-I)^2 ∂P) = moment P 1 0-I^2 := by
    rw [et]
    have H := integral_add (hI2.sub (hI1.const_mul (2*I))) (integrable_const (I^2))
    simp only [Pi.add_apply,Pi.sub_apply] at H
    rw [H,integral_sub hI2 (hI1.const_mul (2*I)),integral_const_mul,hI,hJ]
    simp only [integral_const,probReal_univ,one_smul]
    ring
  have hn : 0≤∫ t : ℝ, (t⁻¹-I)^2 ∂P := integral_nonneg (fun _ => sq_nonneg _)
  rw [← hEq]
  by_contra! hp
  have hz := le_antisymm hp hn
  have hZero : (fun t : ℝ => (t⁻¹-I)^2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hF).1 hz
  have hk : ∀ᵐ t ∂P, t⁻¹=I := by
    filter_upwards [hZero] with t ht
    have he : (t⁻¹-I)*(t⁻¹-I)=0 := by
      simpa only [pow_two] using (show (t⁻¹-I)^2=0 from ht)
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).elim id id)
  have hZ : P {t : ℝ | t⁻¹≠I}=0 := by simpa [ae_iff] using hk
  have hFind (i j : ℝ) (h : 0<P (Ioo i j)) :
      ∃ t∈Ioo i j, t⁻¹=I := by
    by_contra! H
    exact h.ne' (measure_mono_null (show Ioo i j ⊆ {t : ℝ | t⁻¹≠I} from fun t ht => H t ht) hZ)
  obtain ⟨t,ht,he₁⟩ := hFind l r h1
  obtain ⟨s,hs,he₂⟩ := hFind u v h2
  have hN : t<s := ht.2.trans_le hSep |>.trans hs.1
  exact hN.ne (inv_injective (he₁.trans he₂.symm))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem actual_normalized_clamped_inverse_variance_strict (S : SpectralPort ι)
    (M x a b δ : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) (hv : ∀ i, 0<S.w i) (hDist : Function.Injective (baseGap S)) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let P := normalizedActualClamped Q
    0<moment P 1 0-(moment P 0 0)^2 := by
  intro Q P
  let s := 4*lowest S x
  have hF := (SAQG.Release.MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hd hg).1
  change 0<SAQG.Release.MixedInverse.physicalInertia Q M at hF
  have hQ : Q.mu univ≠0 := by
    intro h
    unfold SAQG.Release.MixedInverse.physicalInertia at hF
    simp [Measure.real_def,h] at hF
  haveI : IsProbabilityMeasure P := normalized_actual_clamped_probability Q hQ
  haveI : IsFiniteMeasure Q.mu := Q.finite
  have hgP : ∀ᵐ t ∂P, Q.minGap≤t := Measure.ae_smul_measure Q.gap _
  have hp (l r : ℝ) (hlr : l<r) (hr : s<r) : 0<P (Ioo l r) := by
    have H := actual_clamped_mass_open_above S x a b δ l r hx ha hb hd hg hv hDist hlr hr
    change 0<Q.mu (Ioo l r) at H
    unfold P normalizedActualClamped
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.inv_pos.2 (measure_ne_top _ _)).ne' H.ne'
  exact inverse_variance_pos_on_two_intervals P Q.minGap (s+1) (s+2) (s+3) (s+4)
    Q.gap_pos hgP (hp _ _ (by linarith) (by linarith))
    (hp _ _ (by linarith) (by linarith)) (by linarith)

#print axioms inverse_variance_pos_on_two_intervals
#print axioms actual_normalized_clamped_inverse_variance_strict
end
end SAQG.Release.ActualInverseVariance
