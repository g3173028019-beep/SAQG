import Release.ReleasedHighStrip
import Release.MeasuredContinuumLowerBound

/-! A strict physical Poisson floor at each energy above the actual
clamped onset. The result concerns Im K, not a released RN value. -/
namespace SAQG.Release.MeasuredClampedImFloor
open MeasureTheory Set SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LoadedSecular
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredAllTimelike
open SAQG.Release.MeasuredContinuumLowerBound SAQG.Release.ReleasedHighStrip
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 850000

private theorem local_poisson_floor {s ε y : ℝ} (he : 0<ε)
    (hy : y∈Ioc (s-ε) (s+ε)) : (2*ε)⁻¹≤Boundary.poisson s ε y := by
  have hq : (y-s)^2≤ε^2 := by
    nlinarith [mul_nonneg (show 0≤ε-(y-s) by linarith [hy.2])
      (show 0≤ε+(y-s) by linarith [hy.1])]
  have hD : 0<(y-s)^2+ε^2 := by positivity
  unfold Boundary.poisson
  rw [le_div_iff₀ hD,mul_comm,← div_eq_mul_inv,div_le_iff₀ (show 0<2*ε by positivity)]
  nlinarith

theorem actual_clamped_im_bound_of_local_mass (Q : PositiveShearMeasure)
    (M c b s ε : ℝ) (hM : 0<M) (hc : 0<c) (hb : 0<b) (he : 0<ε)
    (hs : c≤s-ε) (hMass : b*((s+ε)-(s-ε))≤Q.mu.real (Ioc (s-ε) (s+ε))) :
    let K := clampedComplex Q M (Boundary.denominator s ε 0)
    M/(32*Real.pi^2)*(b*c^2) ≤ -K.im := by
  intro K
  have hFin : IsFiniteMeasure Q.mu := Q.finite
  let J := Ioc (s-ε) (s+ε)
  let f := fun y => y^2*Boundary.poisson s ε y
  have hf := squaredPoisson_integrable Q.mu s ε he
  have hL (y : ℝ) (hy : y∈J) : c^2*(2*ε)⁻¹≤f y := by
    have hyc : c≤y := hs.trans hy.1.le
    exact mul_le_mul (pow_le_pow_left₀ hc.le hyc _) (local_poisson_floor he hy)
      (by positivity) (sq_nonneg y)
  have h₁ : Q.mu.real J*(c^2*(2*ε)⁻¹)≤∫ y in J, f y ∂Q.mu := by
    have H := setIntegral_mono_on (integrableOn_const (by finiteness : Q.mu J ≠ ∞))
      hf.integrableOn (measurableSet_Ioc (a:=s-ε) (b:=s+ε)) hL
    simpa only [integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ] using H
  have h₂ : b*c^2≤Q.mu.real J*(c^2*(2*ε)⁻¹) := by
    have h := mul_le_mul_of_nonneg_right hMass (by positivity : 0≤c^2*(2*ε)⁻¹)
    have hEq : b*(s+ε-(s-ε))*(c^2*(2*ε)⁻¹)=b*c^2 := by
      field_simp [he.ne']; ring
    rw [hEq] at h
    exact h
  have h₃ := setIntegral_le_integral (s:=J) hf
    (ae_of_all _ fun y => (by unfold f Boundary.poisson; positivity : 0≤f y))
  have hSpec := clamped_lip_im_exact Q M s ε he
  have hh := mul_le_mul_of_nonneg_left (h₂.trans (h₁.trans h₃))
    (by positivity : 0≤M/(32*Real.pi^2))
  change -2*K.im = 2*(M/(32*Real.pi^2))*(∫ y, f y ∂Q.mu) at hSpec
  linarith

private theorem physical_real_interval_floor (μ : Measure ℝ) [IsFiniteMeasure μ]
    (w : ℝ → ℝ≥0∞) (hμ : μ=volume.withDensity w)
    (A B l r β : ℝ) (hl : A≤l) (hr : r≤B) (he : l<r) (hb : 0≤β)
    (hwB : ∀ y∈Icc A B, ENNReal.ofReal β≤w y) :
    β*(r-l)≤μ.real (Ioc l r) := by
  have hLo : ENNReal.ofReal (β*(r-l))≤μ (Ioc l r) := by
    rw [hμ,withDensity_apply _ measurableSet_Ioc,ENNReal.ofReal_mul hb,
      ← Real.volume_Ioc,← Measure.restrict_apply_univ]
    rw [← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc l r) measurableSet_Ioc] with y hy
    exact hwB y ⟨hl.trans hy.1.le,hy.2.trans hr⟩
  have H := ENNReal.toReal_mono (measure_ne_top μ _) hLo
  rw [ENNReal.toReal_ofReal (by positivity : 0≤β*(r-l))] at H
  exact H

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Any strictly above-edge physical probe has an actual uniform
negative imaginary part for K as the lower lip is approached. This
uses the compact true clamped floor, without q or N pointwise limits. -/
theorem actual_clamped_im_floor_at_probe (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ s : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ j, δ≤S.mass j^2) (hv : ∀ j, 0<S.w j) (hDist : Function.Injective (baseGap S))
    (hs : 4*lowest S x<s) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    ∃ c>0, ∃ ε₀>0, ∀ ε : ℝ, 0<ε → ε<ε₀ →
      c≤-(clampedComplex Q M (Boundary.denominator s ε 0)).im := by
  intro Q
  let A := (s+4*lowest S x)/2
  let U := s+1
  let w := actualClampedDensityENNReal S x a b
  have hP : 0<lowest S x := by rw [lowest_eq S x hx]; exact (loadedPort S x hx).positive _
  have hLo : 4*lowest S x<A := by unfold A; linarith
  have hAS : A<s := by unfold A; linarith
  have hAU : A≤U := by unfold U; linarith
  have hA : 0<A := (by positivity : 0<4*lowest S x).trans hLo
  obtain ⟨β,hβ,hFloor⟩ :=
    actual_clamped_density_uniform_floor S B x a b A U hx ha hb hv hDist hLo hAU
  have hFin : IsFiniteMeasure Q.mu := Q.finite
  have hμ : Q.mu=volume.withDensity w := actual_mixed_measure_density S x a b δ hx hd hg
  refine ⟨M/(32*Real.pi^2)*(β*A^2),by positivity,min (s-A) (U-s),
    lt_min (sub_pos.mpr hAS) (by unfold U; linarith),?_⟩
  intro ε hε hε₀
  have hl : A≤s-ε := by
    have H := hε₀.trans_le (min_le_left (s-A) (U-s))
    linarith
  have hr : s+ε≤U := by
    have H := hε₀.trans_le (min_le_right (s-A) (U-s))
    linarith
  have hMass := physical_real_interval_floor Q.mu w hμ A U (s-ε) (s+ε) β hl hr (by linarith) hβ.le hFloor
  exact actual_clamped_im_bound_of_local_mass Q M A β s ε hM hA hβ hε hl hMass

#print axioms actual_clamped_im_bound_of_local_mass
#print axioms actual_clamped_im_floor_at_probe

end
end SAQG.Release.MeasuredClampedImFloor
