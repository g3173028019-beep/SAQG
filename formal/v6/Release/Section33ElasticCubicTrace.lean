import Release.Section33ElasticCubicPolynomial
import Release.Section33UniformPVHolder

/-! The physical cut's unmatched resolvent has a genuine uniform
half-Hölder modulus and inverse-energy amplitude. The subsequent
elastic density estimate uses this same trace and no extra tail law. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory Complex
open scoped Topology ENNReal
namespace SAQG.Release.Section33
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.HalfLineOptical SAQG.Release.RecordBandOptics
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredRealBoundary
open SAQG.Release.MeasuredAllTimelike SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Release.ActualInverseMoments SAQG.Release.LogDispersion

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def elasticCubicPolynomial (F : ℝ) (p : ℂ × ℂ) : ℝ :=
  (9*F/Real.pi)*p.1.im*Complex.normSq p.2*(3*p.1.re^2-p.1.im^2)^2

theorem actual_uLip_uniform_inverse_bound (S : SpectralPort ι)
    (M x a b δ : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S)) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    ∃ C≥0, ∀ᶠ s : ℝ in atTop, ‖uLip F s (fixedLip p M lo s)‖≤C/s := by
  intro Q F p lo
  let U := MixedKernelLog.ceilingMass S (x+a+b)
  let μ := actualSamples S x a b
  let C := M*a*b/(16*Real.pi^2)
  let D := Real.pi*(M/(32*Real.pi^2))*(4*μ.real univ)
  let K := fullLip Q μ U M
  have hF : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hδ hg).1
  have U0 : 0<U := by
    have A : 0≤∑ i,S.mass i^2 := Finset.sum_nonneg fun _ _=>sq_nonneg _
    unfold U MixedKernelLog.ceilingMass
    linarith
  have HD : 0≤D := by unfold D; positivity
  have H : Tendsto (fun s=>(K s).re/Real.log s) atTop (𝓝 C) := by
    simpa only [div_one] using
      physical_real_lip_log_coefficient S M x a b δ 1 hM.le hx ha.le hb.le hδ hg (by norm_num)
  refine ⟨(1+(|C|+1+D)/F),by positivity,?_⟩
  filter_upwards [(H.abs.eventually_le_const (lt_add_one |C|)),eventually_gt_atTop lo,
    eventually_gt_atTop (16*U),eventually_gt_atTop (1:ℝ)] with s Hre hs hS s1
  have s0 : 0<s := by linarith
  have log0 : 0<Real.log s := Real.log_pos s1
  have P : |(K s).re|≤(|C|+1)*s := by
    rw [abs_div,abs_of_pos log0] at Hre
    exact ((div_le_iff₀ log0).mp Hre).trans
      (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos s0).trans (by linarith)) (by positivity))
  have I : |(K s).im|≤D := by
    unfold K D
    rw [fullLip_imaginary_exact Q μ U M s s0.ne',abs_neg,abs_mul,
      abs_of_nonneg (by positivity : 0≤Real.pi*(M/(32*Real.pi^2)))]
    obtain ⟨X,Y⟩ := highWeight_bounds U0 μ s
    rw [abs_of_nonneg X]
    exact mul_le_mul_of_nonneg_left Y (by positivity)
  have KBound : ‖K s‖≤(|C|+1+D)*s :=
    (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add P I).trans
      (by nlinarith only [mul_le_mul_of_nonneg_left s1.le HD]))
  have E : fixedLip p M lo s=K s :=
    (actual_fixed_cut_matches_high S M x a b δ s hM hx ha hb hδ hg hv hd hs hS).1
  rw [E]
  unfold uLip
  rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos s0]
  apply div_le_div_of_nonneg_right _ s0.le
  calc
    _ ≤ ‖(1:ℂ)‖+‖hLip F s (K s)‖ := norm_sub_le _ _
    _ = 1+‖K s‖/(F*s) := by
      unfold hLip
      rw [norm_one,norm_div,norm_mul,norm_neg,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_pos hF,abs_of_pos s0]
    _ ≤ 1+(|C|+1+D)/F := by
      exact add_le_add le_rfl ((div_le_div_of_nonneg_right KBound (by positivity : 0≤F*s)).trans_eq
        (mul_div_mul_right _ _ s0.ne'))

theorem original_actual_elastic_cubic_trace (S : SpectralPort ι)
    (M x a b δ : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S)) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    ∃ (V : ℝ→ℂ) (C B : ℝ), 0≤C ∧ 0≤B ∧
      (∀ s t : ℝ, |t-s|<1 → ‖V t-V s‖≤C*Real.sqrt |t-s|) ∧
      (∀ᶠ s : ℝ in atTop, ‖V s‖≤B/s) ∧
      (∀ᶠ s : ℝ in atTop, squareCutWeight S F M x a b s =
        elasticCubicPolynomial F (V s,1+(s:ℂ)*V s)) := by
  intro Q F
  let P := normalizedActualClamped Q
  let p := clampedRepresentative S x a b
  let lo := 4*lowest S x
  let r : ℝ := 1/8
  let f := fun y=>p y/Q.mu.real univ
  let V := fun s : ℝ=>(PrincipalValue.principalValue f s r:ℂ)+(↑(Real.pi*f s):ℂ)*I
  have hF : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hδ hg).1
  have hQ : Q.mu univ≠0 := by
    intro H
    unfold F MixedInverse.physicalInertia at hF
    simp [Measure.real_def,H] at hF
  have qMass : 0<Q.mu.real univ := by
    have : IsFiniteMeasure Q.mu := Q.finite
    exact ENNReal.toReal_pos hQ (measure_ne_top _ _)
  have hlo : 0<lo := by
    unfold lo; rw [lowest_eq S x hx]
    positivity [(loadedPort S x hx).positive (firstIndex S x hx)]
  have r0 : 0<r := by norm_num [r]
  obtain ⟨Bp,B0,Lp,L0,hB,hL⟩ := actual_clamped_density_uniform_controls S M x a b δ hM hx ha hb hδ hg hv hd
  let B := Bp/Q.mu.real univ
  let L := Lp/Q.mu.real univ
  have fB (y : ℝ) : |f y|≤B := by
    unfold f B
    rw [abs_div,abs_of_pos qMass]
    exact div_le_div_of_nonneg_right (hB y) qMass.le
  have l0 : 0≤L := div_nonneg L0 qMass.le
  have Lip (s t : ℝ) (h : |t-s|<1) : |f t-f s|≤L*|t-s| := by
    unfold f L
    rw [←sub_div,abs_div,abs_of_pos qMass,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hL s t h) qMass.le
  have fm : Measurable f := ((actualClampedDensity_measurable S x a b).ennreal_toReal).div_const _
  have fi : Integrable f :=
    ((spectralDensity_integrable Q).congr (actual_mixed_density_representative S x a b δ hx hδ hg).symm).div_const _
  have fw : Integrable (fun y : ℝ=>f y/(1+|y|)) := fi.abs.mono'
    (fm.div (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun y=>by
      simp only [Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity : 0≤1+|y|)]
      exact div_le_self (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg y)))
  have fc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have K : LipschitzOnWith ⟨L,l0⟩ f (Icc (s-1/4) (s+1/4)) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro y hy t ht
      rw [Real.dist_eq,Real.dist_eq]
      apply Lip
      rw [abs_lt]
      exact ⟨by linarith only [hy.1,ht.2],by linarith only [hy.2,ht.1]⟩
    exact (K.continuousOn s ⟨by linarith,by linarith⟩).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨A,a0,AHolder⟩ := signed_pv_uniform_half_holder f L r l0 r0 (by norm_num [r]) fm fi Lip
  have Vmatch (s : ℝ) (hs : lo<s) :
      V s=uLip F s (fixedLip p M lo s) := by
    let z := fun ε : ℝ=>Boundary.denominator s ε 0
    let K := fixedLip p M lo s
    have zL : Tendsto z (𝓝[>] (0:ℝ)) (𝓝 (-(s:ℂ))) := by
      have h : ContinuousAt z (0:ℝ) := by unfold z Boundary.denominator; fun_prop
      have hZ : z 0=-(s:ℂ) := by simp [z,Boundary.denominator]
      rw [←hZ]
      exact h.tendsto.mono_left nhdsWithin_le_nhds
    have zLow : Tendsto z (𝓝[>] (0:ℝ)) (𝓝[Lower] (-(s:ℂ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨zL,?_⟩
      filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),0<ε from self_mem_nhdsWithin] with ε h
      simp [z,Boundary.denominator,Complex.mul_im,h]
    have R := (signed_joint_real_boundary f r s L r0 l0 fm fc.continuousAt fi
      (fun a b h=>Lip a b (h.trans (by norm_num [r])))).comp zLow
    have I' := (signed_poisson_joint_boundary f B s fm fB fc.continuousAt fw).comp zLow
    have JU : Tendsto (fun ε=>signedComplexResolvent P (fun _=>1) (z ε))
        (𝓝[>] (0:ℝ)) (𝓝 (V s)) := by
      refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp R).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp I').mul_const I)).congr (fun ε=>?_ )
      change (((signedComplexResolvent volume f (z ε)).re:ℝ):ℂ)+
        (((signedComplexResolvent volume f (z ε)).im:ℝ):ℂ)*I=_
      rw [Complex.re_add_im]
      exact (actual_normalized_density_resolvent S x a b δ hx hδ hg (z ε)).symm
    have O0 : (F:ℂ)≠0 := by exact_mod_cast hF.ne'
    have S0 : (-(s:ℂ))≠0 := neg_ne_zero.mpr (by exact_mod_cast (hlo.trans hs).ne')
    have H := (actual_fixed_lip S M x a b δ s hM hx ha hb hδ hg hv hd hs).1
    have U' : Tendsto (fun ε=> (1-clampedComplex Q M (z ε)/((F:ℂ)*z ε))/z ε)
        (𝓝[>] (0:ℝ)) (𝓝 (uLip F s K)) :=
      (tendsto_const_nhds.sub (H.div (zL.const_mul (F:ℂ)) (mul_ne_zero O0 S0))).div zL S0
    refine tendsto_nhds_unique JU (U'.congr' ?_)
    filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),0<ε from self_mem_nhdsWithin] with ε h
    have lZ : (z ε).im<0 := by simp [z,Boundary.denominator,Complex.mul_im,h]
    rw [←div_div]
    exact original_actual_normalized_clamped_complex_U Q M hM hQ (z ε) lZ
  obtain ⟨D,D0,HA⟩ := actual_uLip_uniform_inverse_bound S M x a b δ hM hx ha hb hδ hg hv hd
  refine ⟨V,A+Real.pi*L,D,by positivity,D0,?_,?_,?_⟩
  · intro s t h
    have HE : |t-s|≤Real.sqrt |t-s| := by
      have e := Real.sq_sqrt (abs_nonneg (t-s))
      have q := Real.sqrt_nonneg |t-s|
      by_cases H : |t-s|=0
      · simp [H]
      · have p := Real.sqrt_pos.2 (lt_of_le_of_ne (abs_nonneg _) (Ne.symm H))
        have q1 : Real.sqrt |t-s|≤1 := (Real.sqrt_le_left (by norm_num)).mpr (by simpa using h.le)
        calc
          _ = (Real.sqrt |t-s|)^2 := e.symm
          _ ≤ _ := by rw [pow_two]; exact mul_le_of_le_one_right q q1
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have HR : (V t-V s).re=PrincipalValue.principalValue f t r-PrincipalValue.principalValue f s r := by
      simp [V,Complex.mul_re]
    have HI : (V t-V s).im=Real.pi*(f t-f s) := by simp [V,Complex.mul_im,mul_sub]
    rw [HR,HI,abs_mul,abs_of_pos Real.pi_pos,add_mul]
    simpa only [mul_assoc] using add_le_add (AHolder s t h) (mul_le_mul_of_nonneg_left ((Lip s t h).trans
      (mul_le_mul_of_nonneg_left HE l0)) Real.pi_pos.le)
  · filter_upwards [HA,eventually_gt_atTop lo] with s H hs
    exact (congrArg norm (Vmatch s hs)).trans_le H
  · filter_upwards [eventually_gt_atTop lo] with s hs
    let K := fixedLip p M lo s
    have s0 : (s:ℂ)≠0 := by exact_mod_cast (hlo.trans hs).ne'
    have MV : V s=uLip F s K := Vmatch s hs
    have R : 1+(s:ℂ)*V s=hLip F s K := by
      rw [MV,uLip]
      field_simp [s0]
      ring
    unfold elasticCubicPolynomial
    rw [R,MV]
    exact original_actual_elastic_cubic_polynomial S M x a b δ s hM hx ha hb hδ hg hv hd hs

#print axioms actual_uLip_uniform_inverse_bound
#print axioms original_actual_elastic_cubic_trace
end SAQG.Release.Section33
