import Dynamics.ShearReleasedForward
import Dynamics.ShearClampedInterval
import Release.ReleasedAnalyticIdentity

/-! The full no-gap released forward law on the genuine retarded
domain, with both compliance d and escaped clamped constant f∞.
The same positive measure that is constructed on the positive axis
is then used in interval inversion, including singular atoms. -/
namespace SAQG.Full.Dynamics.ShearForwardIdentity
open MeasureTheory Set Filter SAQG.Release
open SAQG.Release.ReleasedAnalyticIdentity
open SAQG.Full.Dynamics.ShearClampedInterval
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 900000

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

def originalReleasedComplex (N : Measure ℝ) (F d : ℝ) (z : ℂ) : ℂ :=
  (d:ℂ)+((F:ℂ)*z)⁻¹+∫ t : ℝ,((t:ℂ)+z)⁻¹ ∂N

private theorem clamped_law_factor (μ : Measure ℝ) [IsFiniteMeasure μ]
    (U : ∀ᵐ y ∂μ,0≤y) (c : ℝ) {z : ℂ} (Z : z∈retardedDomain) :
    clampedLawComplex μ c z=(c:ℂ)*z+z*((μ.real univ:ℂ)-z*resolventTransform μ (-z)) := by
  have I := finite_retarded_resolvent_integrable μ U Z
  have J : (∫ y : ℝ,(y:ℂ)/((y:ℂ)+z) ∂μ)=(μ.real univ:ℂ)-z*resolventTransform μ (-z) := by
    calc
      _ = ∫ y : ℝ,1-z*((y:ℂ)+z)⁻¹ ∂μ := by
        apply integral_congr_ae
        filter_upwards [U] with y Y
        field_simp [add_retarded_ne_zero Z Y]
        ring
      _ = _ := by
        rw [integral_sub (integrable_const 1) (I.const_mul z),integral_const,
          Complex.real_smul,mul_one,integral_const_mul,finite_retarded_integral]
  unfold clampedLawComplex
  rw [integral_const_mul,J]

private theorem clamped_law_analytic (μ : Measure ℝ) [IsFiniteMeasure μ]
    (U : ∀ᵐ y ∂μ,0≤y) (c : ℝ) : AnalyticOn ℂ (clampedLawComplex μ c) retardedDomain := by
  have H := finite_retarded_analytic μ U
  have hc : AnalyticOn ℂ (fun _ : ℂ=>(c:ℂ)) retardedDomain := analyticOn_const
  have hm : AnalyticOn ℂ (fun _ : ℂ=>(μ.real univ:ℂ)) retardedDomain := analyticOn_const
  have A : AnalyticOn ℂ (fun z : ℂ=>(c:ℂ)*z+
      z*((μ.real univ:ℂ)-z*resolventTransform μ (-z))) retardedDomain :=
    (hc.mul analyticOn_id).add (analyticOn_id.mul (hm.sub (analyticOn_id.mul H)))
  exact A.congr (fun _ Z=>(clamped_law_factor μ U c Z))

private theorem released_law_analytic
    (N : Measure ℝ) (F d : ℝ) (F0 : 0<F) (H : ∀ᵐ t ∂N,0≤t)
    (I : Integrable (fun t : ℝ=>(t+1)⁻¹) N) :
    AnalyticOn ℂ (originalReleasedComplex N F d) retardedDomain := by
  have A : AnalyticOn ℂ (fun z : ℂ=>(d:ℂ)+releasedHolomorphic N F z) retardedDomain :=
    analyticOn_const.add (releasedHolomorphic_analytic N F F0 H I)
  apply A.congr
  intro z Z
  unfold originalReleasedComplex releasedHolomorphic
  rw [(released_integral_analytic_reduction N H I Z).2]
  ring

private theorem clamped_law_on_real (μ : Measure ℝ) [IsFiniteMeasure μ]
    (c z : ℝ) :
    clampedLawComplex μ c (z:ℂ)=((z*(c+∫ y,y/(y+z) ∂μ):ℝ):ℂ) := by
  unfold clampedLawComplex
  have E : (∫ y : ℝ,(z:ℂ)*((y:ℂ)/((y:ℂ)+(z:ℂ))) ∂μ)=
      (((z*(∫ y,y/(y+z) ∂μ)):ℝ):ℂ) := by
    rw [←integral_const_mul,←integral_complex_ofReal]
    apply integral_congr_ae
    exact .of_forall (fun y=>by push_cast; rfl)
  rw [E]
  push_cast
  ring

private theorem released_law_on_real (N : Measure ℝ) (F d z : ℝ) :
    originalReleasedComplex N F d (z:ℂ)=(originalReleasedD N F d z:ℝ) := by
  unfold originalReleasedComplex originalReleasedD
  have E : (∫ y : ℝ,((y:ℂ)+(z:ℂ))⁻¹ ∂N)=((∫ y,(y+z)⁻¹ ∂N : ℝ):ℂ) := by
    rw [←integral_complex_ofReal]
    apply integral_congr_ae
    exact .of_forall (fun y=>by push_cast; rfl)
  rw [E]
  push_cast
  rfl

theorem original_released_forward_retarded (N : Measure ℝ) (F d : ℝ)
    (F0 : 0<F) (D : 0≤d) (I : Integrable (fun t : ℝ=>(1+t)⁻¹) N)
    (H : ∀ᵐ t ∂N,0<t) :
    ∃ c≥0,∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ y ∂μ,0<y) ∧
      F=c+μ.real univ ∧
      ∀ z∈retardedDomain, (originalReleasedComplex N F d z)⁻¹=clampedLawComplex μ c z := by
  obtain ⟨c,C,μ,M,U,E,P⟩ := original_released_law_positive_forward N F d F0 D I H
  let _ := M
  let f := fun z=>originalReleasedComplex N F d z*clampedLawComplex μ c z
  have I' : Integrable (fun t : ℝ=>(t+1)⁻¹) N := by simpa only [add_comm (1:ℝ)] using I
  have A : AnalyticOn ℂ f retardedDomain :=
    (released_law_analytic N F d F0 (H.mono fun _ h=>h.le) I').mul
      (clamped_law_analytic μ (U.mono fun _ h=>h.le) c)
  have R (z : ℝ) (Z : 0<z) : f (z:ℂ)=1 := by
    unfold f
    rw [released_law_on_real,clamped_law_on_real,←Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    have Pz := P z Z
    rw [←Pz.2.2]
    have NZ : (z*originalReleasedD N F d z)≠0 := (mul_pos Z Pz.1).ne'
    calc
      _ = (z*originalReleasedD N F d z)*(z*originalReleasedD N F d z)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ NZ
  have L : (1:ℂ)∈retardedDomain := Or.inl (by norm_num)
  have T := (retardedDomain_open.analyticOn_iff_analyticOnNhd.1 A).eqOn_of_preconnected_of_mem_closure
    analyticOnNhd_const retardedDomain_connected L (positive_real_closure R)
  refine ⟨c,C,μ,M,U,E,fun z Z=>?_⟩
  have J := T Z
  change originalReleasedComplex N F d z*clampedLawComplex μ c z=1 at J
  have Z0 : originalReleasedComplex N F d z≠0 := by intro hz; simp [hz] at J
  calc
    _ = (originalReleasedComplex N F d z)⁻¹*
        (originalReleasedComplex N F d z*clampedLawComplex μ c z) := by rw [J,mul_one]
    _ = _ := by rw [←mul_assoc,inv_mul_cancel₀ Z0,one_mul]

theorem original_released_forward_distribution (N : Measure ℝ) (F d : ℝ)
    (F0 : 0<F) (D : 0≤d) (I : Integrable (fun t : ℝ=>(1+t)⁻¹) N) (H : ∀ᵐ t ∂N,0<t) :
    ∃ c≥0,∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ y ∂μ,0<y) ∧ F=c+μ.real univ ∧
    (∀ z∈retardedDomain, (originalReleasedComplex N F d z)⁻¹=clampedLawComplex μ c z) ∧
    (∀ z>0, (z*originalReleasedD N F d z)⁻¹=c+∫ y,y/(y+z) ∂μ) ∧
    ∀ l r,0≤l → l<r → μ {l}=0 → μ {r}=0 →
      Tendsto (fun ε=>∫ t in Ioc l r,-2*((originalReleasedComplex N F d (Boundary.denominator t ε 0))⁻¹).im)
        (𝓝[>] (0:ℝ)) (𝓝 (2*Real.pi*∫ y in Ioc l r,y^2 ∂μ)) := by
  obtain ⟨c,C,μ,M,Z,Fm,EQ⟩ := original_released_forward_retarded N F d F0 D I H
  let _ := M
  refine ⟨c,C,μ,M,Z,Fm,EQ,?_,fun l r L R Hl Hr=>?_⟩
  · intro z hz
    have hdom : (z:ℂ)∈retardedDomain := Or.inl hz
    have E := EQ (z:ℂ) hdom
    rw [released_law_on_real,clamped_law_on_real,←Complex.ofReal_inv] at E
    have E' : (originalReleasedD N F d z)⁻¹=z*(c+∫ y,y/(y+z) ∂μ) :=
      Complex.ofReal_injective E
    rw [mul_inv_rev,mul_comm (originalReleasedD N F d z)⁻¹,E',←mul_assoc,
      inv_mul_cancel₀ hz.ne',one_mul]
  · apply (actual_clamped_interval_jump_normalization μ l r c L R (Z.mono fun _ Y=>Y.le) Hl Hr).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε E
    apply integral_congr_ae
    exact .of_forall fun t=>by
      change -2*(clampedLawComplex μ c (Boundary.denominator t ε 0)).im =
        -2*((originalReleasedComplex N F d (Boundary.denominator t ε 0))⁻¹).im
      rw [EQ _ (timelike_retarded_mem t ε E)]

#print axioms original_released_forward_retarded
#print axioms original_released_forward_distribution
end
end SAQG.Full.Dynamics.ShearForwardIdentity
