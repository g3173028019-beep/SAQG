import Release.ReleasedMeasureUnique

/-! Analytic identification of the same positive released measure on
the whole retarded domain, from an already proved Euclidean response.
The original matched-port proof in ReleasedAnalyticIdentity is
generalized without changing its weighted integrability argument. -/
namespace SAQG.Full.Dynamics.ShearRetardedGeneric
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics SAQG.Release
open SAQG.Release.MeasuredTimelike SAQG.Release.ReleasedAnalyticIdentity
open SAQG.Release.ReleasedMeasureUnique
open scoped ENNReal Topology
noncomputable section

private theorem retardedDomain_open : IsOpen retardedDomain :=
  (isOpen_lt continuous_const Complex.continuous_re).union
    (isOpen_lt Complex.continuous_im continuous_const)

private theorem retardedDomain_connected : IsPreconnected retardedDomain := by
  apply IsPreconnected.union (1-Complex.I)
  · norm_num [Complex.sub_re]
  · norm_num [Complex.sub_im]
  · exact (convex_halfSpace_gt (Complex.reCLM.toLinearMap.isLinear) (0:ℝ)).isPreconnected
  · exact (convex_halfSpace_lt (Complex.imCLM.toLinearMap.isLinear) (0:ℝ)).isPreconnected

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

private theorem finite_retarded_analytic (N : Measure ℝ) [IsFiniteMeasure N]
    (hN : ∀ᵐ y ∂N, 0 ≤ y) :
    AnalyticOn ℂ (fun z => resolventTransform N (-z)) retardedDomain :=
  (analyticOn_resolventTransform (μ:=N) (𝕜:=ℝ)).comp analyticOn_id.neg
    (fun _ hz => reflected_not_support N hN hz)

private theorem weightedReleased_nonneg (N : Measure ℝ) (hN : ∀ᵐ y ∂N, 0 ≤ y) :
    ∀ᵐ y ∂weightedReleased N, 0 ≤ y :=
  (withDensity_absolutelyContinuous N tailWeight).ae_le hN

private theorem releasedHolomorphic_analytic (N : Measure ℝ) (F : ℝ) (hF : 0 < F)
    (hN : ∀ᵐ y ∂N, 0 ≤ y) (hi : Integrable (fun y : ℝ => (y+1)⁻¹) N) :
    AnalyticOn ℂ (releasedHolomorphic N F) retardedDomain := by
  have hfin := weightedReleased_finite N hN hi
  have hr := finite_retarded_analytic (weightedReleased N) (weightedReleased_nonneg N hN)
  unfold releasedHolomorphic
  exact (((analyticOn_const.mul analyticOn_id).inv fun z hz =>
    mul_ne_zero (by exact_mod_cast hF.ne') (retarded_ne_zero hz)).add analyticOn_const).add
      ((analyticOn_const.sub analyticOn_id).mul hr)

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

/-- Continue the genuine Euclidean relation to the same retarded Q,N
pair without assuming a specialized spectral-port model. -/
theorem shear_retarded_from_actual_euclidean (Q : PositiveShearMeasure) (M F : ℝ) (hF : 0<F)
    (N : Measure ℝ) (hN : ∀ᵐ y ∂N,0≤y) (K : ℝ→ℝ)
    (hEuc : ∀ z : ℝ, 0<z →clampedComplex Q M (z:ℂ)=(K z:ℂ))
    (hEq : ∀ z : ℝ, 0<z →Integrable (fun t : ℝ => (t+z)⁻¹) N ∧
      (K z)⁻¹=(F*z)⁻¹+∫ t,(t+z)⁻¹ ∂N) :
    RetardedPresentation Q M F N := by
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
    have hk := hEuc y hy
    have hInt : (∫ t : ℝ, ((t:ℂ)+(y:ℂ))⁻¹ ∂N) =
        ((∫ t : ℝ, (t+y)⁻¹ ∂N : ℝ):ℂ) := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      exact ae_of_all _ (fun t => by push_cast; rfl)
    have he : (clampedComplex Q M (y:ℂ))⁻¹ =
        ((F:ℂ)*(y:ℂ))⁻¹+∫ t, ((t:ℂ)+(y:ℂ))⁻¹ ∂N := by
      rw [hk,hInt]
      exact_mod_cast (hEq y hy).2
    have Hk : K y ≠ 0 := by
      intro hz
      have hr := (hEq y hy).2
      rw [hz,inv_zero] at hr
      have hv : 0 ≤ ∫ t : ℝ, (t+y)⁻¹ ∂N := by
        apply integral_nonneg_of_ae
        exact hN.mono (fun _ ht => inv_nonneg.mpr (add_nonneg ht hy.le))
      have hp := inv_pos.mpr (mul_pos hF hy)
      linarith
    have hn : clampedComplex Q M (y:ℂ) ≠ 0 := by rw [hk]; exact_mod_cast Hk
    unfold f
    rw [← hH _ hdom,← he,mul_inv_cancel₀ hn]
  have hOne : (1:ℂ) ∈ retardedDomain := Or.inl (by norm_num)
  have hId := (retardedDomain_open.analyticOn_iff_analyticOnNhd.1 hA).eqOn_of_preconnected_of_mem_closure
    analyticOnNhd_const retardedDomain_connected hOne (positive_real_closure hE)
  refine ⟨hN,?_⟩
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

#print axioms shear_retarded_from_actual_euclidean
end
end SAQG.Full.Dynamics.ShearRetardedGeneric
