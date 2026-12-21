import Release.MeasuredTimelike
import Release.MixedInverse
import Mathlib.MeasureTheory.Measure.ResolventTransform
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic

/-! Identify the actual retarded complex reciprocal with the same positive
released measure produced on the Euclidean axis. The only continuation is
an analytic product identity; no released density is assumed. -/
namespace SAQG.Release.ReleasedAnalyticIdentity
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics SAQG.Release.MeasuredTimelike
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000

/-- The right half-plane joined to the lower half-plane. The positive
axis lies inside, and every retarded timelike evaluation lies inside. -/
def retardedDomain : Set ℂ := {z | 0 < z.re} ∪ {z | z.im < 0}

private theorem retardedDomain_open : IsOpen retardedDomain :=
  (isOpen_lt continuous_const Complex.continuous_re).union
    (isOpen_lt Complex.continuous_im continuous_const)

private theorem retardedDomain_connected : IsPreconnected retardedDomain := by
  apply IsPreconnected.union (1-Complex.I)
  · norm_num [Complex.sub_re]
  · norm_num [Complex.sub_im]
  · exact (convex_halfSpace_gt (Complex.reCLM.toLinearMap.isLinear) (0:ℝ)).isPreconnected
  · exact (convex_halfSpace_lt (Complex.imCLM.toLinearMap.isLinear) (0:ℝ)).isPreconnected

theorem timelike_retarded_mem (s ε : ℝ) (he : 0 < ε) :
    Boundary.denominator s ε 0 ∈ retardedDomain := by
  right
  simp [Boundary.denominator,Complex.mul_im,he]

private theorem retarded_ne_zero {z : ℂ} (hz : z ∈ retardedDomain) : z ≠ 0 := by
  rintro rfl
  rcases hz with h|h <;> norm_num at h

private theorem add_retarded_ne_zero {z : ℂ} (hz : z ∈ retardedDomain)
    {t : ℝ} (ht : 0 ≤ t) : (t:ℂ)+z ≠ 0 := by
  intro h
  rcases hz with h'|h'
  · have hr := congrArg Complex.re h
    simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hr
    change 0 < z.re at h'
    linarith
  · have hi := congrArg Complex.im h
    simp only [Complex.add_im,Complex.ofReal_im,Complex.zero_im,zero_add] at hi
    change z.im < 0 at h'
    linarith

private theorem reflected_not_support (N : Measure ℝ)
    (hN : ∀ᵐ y ∂N, 0 ≤ y) {z : ℂ} (hz : z ∈ retardedDomain) :
    -z ∉ (algebraMap ℝ ℂ) '' N.support := by
  rintro ⟨t,ht,h⟩
  have hsup : N.support ⊆ Ici (0:ℝ) :=
    Measure.support_subset_of_isClosed isClosed_Ici hN
  exact (add_retarded_ne_zero hz (hsup ht)) (by change (t:ℂ) = -z at h; rw [h,neg_add_cancel])

private theorem resolvent_eq (z : ℂ) (t : ℝ) :
    resolvent (-z) t = ((t:ℂ)+z)⁻¹ := by
  unfold resolvent
  rw [Ring.inverse_eq_inv']
  change ((t:ℂ)- -z)⁻¹ = _
  rw [sub_neg_eq_add]

private theorem finite_retarded_resolvent_integrable (N : Measure ℝ) [IsFiniteMeasure N]
    (hN : ∀ᵐ y ∂N, 0 ≤ y) {z : ℂ} (hz : z ∈ retardedDomain) :
    Integrable (fun y : ℝ => ((y:ℂ)+z)⁻¹) N :=
  (integrable_resolvent (A:=ℂ) (μ:=N) (reflected_not_support N hN hz)).congr
    (ae_of_all _ (resolvent_eq z))

private theorem finite_retarded_analytic (N : Measure ℝ) [IsFiniteMeasure N]
    (hN : ∀ᵐ y ∂N, 0 ≤ y) :
    AnalyticOn ℂ (fun z => resolventTransform N (-z)) retardedDomain :=
  (analyticOn_resolventTransform (μ:=N) (𝕜:=ℝ)).comp analyticOn_id.neg
    (fun _ hz => reflected_not_support N hN hz)

private theorem finite_retarded_integral (N : Measure ℝ) (z : ℂ) :
    resolventTransform N (-z) = ∫ y : ℝ, ((y:ℂ)+z)⁻¹ ∂N := by
  rw [resolventTransform_apply]
  exact integral_congr_ae (ae_of_all _ (resolvent_eq z))

/-- The released tail is finite after the same weight used to obtain
compactness. This is a real measure, not an assumed density. -/
def tailWeight (y : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1+y)⁻¹)
def weightedReleased (N : Measure ℝ) : Measure ℝ := N.withDensity tailWeight

private theorem tailWeight_measurable : Measurable tailWeight := by unfold tailWeight; fun_prop

theorem weightedReleased_finite (N : Measure ℝ)
    (hN : ∀ᵐ y ∂N, 0 ≤ y) (hi : Integrable (fun y : ℝ => (y+1)⁻¹) N) :
    IsFiniteMeasure (weightedReleased N) := by
  have hm : AEStronglyMeasurable (fun y : ℝ => (1+y)⁻¹) N := by fun_prop
  have hp : ∀ᵐ y ∂N, 0 ≤ (1+y)⁻¹ :=
    hN.mono (fun _ hy => inv_nonneg.mpr (by linarith))
  have hi' : Integrable (fun y : ℝ => (1+y)⁻¹) N := by simpa only [add_comm] using hi
  exact isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable hm hp).2 hi')

private theorem weightedReleased_nonneg (N : Measure ℝ) (hN : ∀ᵐ y ∂N, 0 ≤ y) :
    ∀ᵐ y ∂weightedReleased N, 0 ≤ y :=
  (withDensity_absolutelyContinuous N tailWeight).ae_le hN

private def liftedResolvent (z : ℂ) (y : ℝ) : ℂ :=
  1+(1-z)*((y:ℂ)+z)⁻¹

private theorem density_cancellation {z : ℂ} (hz : z ∈ retardedDomain)
    (y : ℝ) (hy : 0 ≤ y) :
    (tailWeight y).toReal • liftedResolvent z y = ((y:ℂ)+z)⁻¹ := by
  have hp : 0 < 1+y := by linarith
  have hn := add_retarded_ne_zero hz hy
  simp only [tailWeight,ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le),Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one,liftedResolvent]
  have hp' : (1:ℂ)+(y:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp [hn,hp']
  ring

theorem released_integral_analytic_reduction (N : Measure ℝ)
    (hN : ∀ᵐ y ∂N, 0 ≤ y) (hi : Integrable (fun y : ℝ => (y+1)⁻¹) N)
    {z : ℂ} (hz : z ∈ retardedDomain) :
    Integrable (fun y : ℝ => ((y:ℂ)+z)⁻¹) N ∧
      (∫ y : ℝ, ((y:ℂ)+z)⁻¹ ∂N) =
        ((weightedReleased N).real univ:ℂ)+(1-z)*resolventTransform (weightedReleased N) (-z) := by
  have hfin := weightedReleased_finite N hN hi
  have hR := finite_retarded_resolvent_integrable (weightedReleased N)
    (weightedReleased_nonneg N hN) hz
  have hW : Integrable (liftedResolvent z) (weightedReleased N) :=
    (integrable_const 1).add (hR.const_mul (1-z))
  have hF : ∀ᵐ y ∂N, tailWeight y < ∞ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have hEq := hN.mono (density_cancellation hz)
  have hv := (integrable_withDensity_iff_integrable_smul' tailWeight_measurable hF).1 hW
  refine ⟨hv.congr hEq,?_⟩
  calc
    _ = ∫ y : ℝ, liftedResolvent z y ∂weightedReleased N := by
      unfold weightedReleased
      rw [integral_withDensity_eq_integral_toReal_smul tailWeight_measurable hF]
      exact integral_congr_ae (hEq.mono fun _ hy => hy.symm)
    _ = _ := by
      unfold liftedResolvent
      rw [integral_add (integrable_const 1) (hR.const_mul (1-z)),integral_const,
        Complex.real_smul,mul_one,integral_const_mul,finite_retarded_integral]

def releasedHolomorphic (N : Measure ℝ) (F : ℝ) (z : ℂ) : ℂ :=
  ((F:ℂ)*z)⁻¹+((weightedReleased N).real univ:ℂ)+(1-z)*resolventTransform (weightedReleased N) (-z)

private theorem releasedHolomorphic_analytic (N : Measure ℝ) (F : ℝ) (hF : 0 < F)
    (hN : ∀ᵐ y ∂N, 0 ≤ y) (hi : Integrable (fun y : ℝ => (y+1)⁻¹) N) :
    AnalyticOn ℂ (releasedHolomorphic N F) retardedDomain := by
  have hfin := weightedReleased_finite N hN hi
  have hr := finite_retarded_analytic (weightedReleased N) (weightedReleased_nonneg N hN)
  unfold releasedHolomorphic
  exact (((analyticOn_const.mul analyticOn_id).inv fun z hz =>
    mul_ne_zero (by exact_mod_cast hF.ne') (retarded_ne_zero hz)).add analyticOn_const).add
      ((analyticOn_const.sub analyticOn_id).mul hr)

private theorem clampedComplex_factor_eq (Q : PositiveShearMeasure) (M : ℝ)
    {z : ℂ} (hz : z ∈ retardedDomain) :
    clampedComplex Q M z =
      ((M/(32*Real.pi^2):ℝ):ℂ)*z*((Q.mu.real univ:ℂ)-z*resolventTransform Q.mu (-z)) := by
  have hfin := Q.finite
  have hQ : ∀ᵐ y ∂Q.mu, 0 ≤ y := Q.gap.mono (fun _ hy => Q.gap_pos.le.trans hy)
  have hR := finite_retarded_resolvent_integrable Q.mu hQ hz
  have hJ : (∫ y : ℝ, (y:ℂ)/((y:ℂ)+z) ∂Q.mu) =
      (Q.mu.real univ:ℂ)-z*resolventTransform Q.mu (-z) := by
    calc
      _ = ∫ y : ℝ, 1-z*((y:ℂ)+z)⁻¹ ∂Q.mu := by
        apply integral_congr_ae
        filter_upwards [hQ] with y hy
        field_simp [add_retarded_ne_zero hz hy]
        ring
      _ = _ := by
        rw [integral_sub (integrable_const 1) (hR.const_mul z),integral_const,
          Complex.real_smul,mul_one,integral_const_mul,finite_retarded_integral]
  unfold clampedComplex
  rw [integral_const_mul,hJ,mul_assoc]

theorem clampedComplex_retarded_analytic (Q : PositiveShearMeasure) (M : ℝ) :
    AnalyticOn ℂ (clampedComplex Q M) retardedDomain := by
  have hfin := Q.finite
  have hQ : ∀ᵐ y ∂Q.mu, 0 ≤ y := Q.gap.mono (fun _ hy => Q.gap_pos.le.trans hy)
  have hr := finite_retarded_analytic Q.mu hQ
  exact ((analyticOn_const.mul analyticOn_id).mul (analyticOn_const.sub (analyticOn_id.mul hr))).congr
    (fun _ hz => clampedComplex_factor_eq Q M hz)

private theorem positive_real_closure {f : ℂ → ℂ} (he : ∀ x : ℝ, 0 < x → f (x:ℂ) = 1) :
    (1:ℂ) ∈ closure ({z | f z = 1} \ {(1:ℂ)}) := by
  have hC : (1:ℝ) ∈ closure (Ioi (1:ℝ)) := by
    rw [closure_Ioi]
    exact self_mem_Ici
  have hc : Complex.ofReal 1 ∈ closure (Complex.ofReal '' Ioi (1:ℝ)) :=
    image_closure_subset_closure_image Complex.continuous_ofReal (mem_image_of_mem _ hC)
  apply closure_mono _ (show (1:ℂ) ∈ closure (Complex.ofReal '' Ioi (1:ℝ)) by simpa using hc)
  rintro z ⟨y,hy,rfl⟩
  have hp : 0 < y := zero_lt_one.trans hy
  exact ⟨he y hp,fun h => (ne_of_gt hy) (by exact_mod_cast (show (y:ℂ) = 1 from h))⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positive-axis spectral identity, with the same positive measure,
continues to the actual retarded reciprocal on the connected domain. -/
theorem released_actual_retarded (S : SpectralPort ι)
    (M x a b δ : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := MixedInverse.physicalInertia Q M
    ∃ N : Measure ℝ, (∀ᵐ y ∂N, 4*δ ≤ y) ∧
      (∀ z > 0, Integrable (fun y : ℝ => (y+z)⁻¹) N) ∧
      ∀ z ∈ retardedDomain, Integrable (fun y : ℝ => ((y:ℂ)+z)⁻¹) N ∧
        (clampedComplex Q M z)⁻¹ = ((F:ℂ)*z)⁻¹+∫ y, ((y:ℂ)+z)⁻¹ ∂N := by
  intro Q F
  obtain ⟨hF,_,N,hgap,hEq⟩ := MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hd hg
  have hN : ∀ᵐ y ∂N, 0 ≤ y := hgap.mono fun _ h => (by positivity : 0 ≤ 4*δ).trans h
  have hi := (hEq 1 zero_lt_one).1
  let f (z : ℂ) := clampedComplex Q M z*releasedHolomorphic N F z
  have hA : AnalyticOn ℂ f retardedDomain :=
    (clampedComplex_retarded_analytic Q M).mul (releasedHolomorphic_analytic N F hF hN hi)
  have hH (z : ℂ) (hz : z ∈ retardedDomain) :
      ((F:ℂ)*z)⁻¹+(∫ y : ℝ, ((y:ℂ)+z)⁻¹ ∂N) = releasedHolomorphic N F z := by
    rw [(released_integral_analytic_reduction N hN hi hz).2]
    unfold releasedHolomorphic
    ring
  have hE (y : ℝ) (hy : 0 < y) : f (y:ℂ) = 1 := by
    have hdom : (y:ℂ) ∈ retardedDomain := Or.inl hy
    have hk := actual_clampedComplex_euclidean S M x a b δ y hx hd hg hy.le
    have hInt : (∫ t : ℝ, ((t:ℂ)+(y:ℂ))⁻¹ ∂N) =
        ((∫ t : ℝ, (t+y)⁻¹ ∂N : ℝ):ℂ) := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      exact ae_of_all _ (fun t => by push_cast; rfl)
    have he : (clampedComplex Q M (y:ℂ))⁻¹ =
        ((F:ℂ)*(y:ℂ))⁻¹+∫ t, ((t:ℂ)+(y:ℂ))⁻¹ ∂N := by
      change (clampedComplex (mixedExposureShearMeasure S x a b δ hx hd hg) M (y:ℂ))⁻¹ = _
      rw [hk,hInt]
      exact_mod_cast (hEq y hy).2
    have hk₀ : pairKernelZ S.dynamics M x a b y ≠ 0 := by
      intro hz
      have hr := (hEq y hy).2
      rw [hz,inv_zero] at hr
      have hv : 0 ≤ ∫ t : ℝ, (t+y)⁻¹ ∂N := by
        apply integral_nonneg_of_ae
        exact hN.mono (fun _ ht => inv_nonneg.mpr (add_nonneg ht hy.le))
      have hp := inv_pos.mpr (mul_pos hF hy)
      linarith
    have hn : clampedComplex Q M (y:ℂ) ≠ 0 := by
      change clampedComplex (mixedExposureShearMeasure S x a b δ hx hd hg) M (y:ℂ) ≠ 0
      rw [hk]
      exact_mod_cast hk₀
    unfold f
    rw [← hH _ hdom,← he,mul_inv_cancel₀ hn]
  have hOne : (1:ℂ) ∈ retardedDomain := Or.inl (by norm_num)
  have hId := (retardedDomain_open.analyticOn_iff_analyticOnNhd.1 hA).eqOn_of_preconnected_of_mem_closure
    analyticOnNhd_const retardedDomain_connected hOne (positive_real_closure hE)
  refine ⟨N,hgap,fun z hz => (hEq z hz).1,?_⟩
  intro z hz
  refine ⟨(released_integral_analytic_reduction N hN hi hz).1,?_⟩
  have hprod := hId hz
  change clampedComplex Q M z*releasedHolomorphic N F z = 1 at hprod
  have hn : clampedComplex Q M z ≠ 0 := by intro h; simp [h] at hprod
  rw [hH z hz]
  calc
    _ = (clampedComplex Q M z)⁻¹*(clampedComplex Q M z*releasedHolomorphic N F z) := by
      rw [hprod,mul_one]
    _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]

#print axioms timelike_retarded_mem
#print axioms weightedReleased_finite
#print axioms released_integral_analytic_reduction
#print axioms clampedComplex_retarded_analytic
#print axioms released_actual_retarded

end
end SAQG.Release.ReleasedAnalyticIdentity
