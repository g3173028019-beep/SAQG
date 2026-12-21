import Release.Section33PhysicalClampedControls
import Release.Section33SignedRealJoint

/-! Through the exact actual lower lip, one continuous bounded scalar
density supplies the original cubic imaginary discontinuity everywhere,
including its zero edge and gap. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Filter MeasureTheory Complex
open scoped Topology ENNReal NNReal
namespace SAQG.Release.Section33
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.LogDispersion SAQG.Release.RecordBandOptics
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredAllTimelike
open SAQG.Release.MeasuredOpticalFromRegularity SAQG.Release.ActualInverseMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
theorem actual_normalized_density_resolvent (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0≤x) (hδ : 0<δ) (hg : ∀ i,δ≤S.mass i^2) (z : ℂ) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let p := clampedRepresentative S x a b
    signedComplexResolvent (normalizedActualClamped Q) (fun _=>1) z =
      signedComplexResolvent volume (fun y=>p y/Q.mu.real univ) z := by
  intro Q p
  let d := actualClampedDensityENNReal S x a b
  have dM : Measurable d := actualClampedDensity_measurable S x a b
  have dI : ∀ᵐ y ∂volume, d y<∞ := by
    have : IsFiniteMeasure Q.mu := Q.finite
    have H : Q.mu=volume.withDensity d := actual_mixed_measure_density S x a b δ hx hδ hg
    apply ae_lt_top dM
    rw [←setLIntegral_univ,←withDensity_apply d MeasurableSet.univ,←H]
    exact (measure_lt_top Q.mu univ).ne
  unfold signedComplexResolvent normalizedActualClamped
  rw [integral_smul_measure,ENNReal.toReal_inv]
  have H : Q.mu=volume.withDensity d := actual_mixed_measure_density S x a b δ hx hδ hg
  conv_lhs => arg 2; rw [H,integral_withDensity_eq_integral_toReal_smul dM dI]
  rw [←integral_smul]
  exact integral_congr_ae (ae_of_all _ (fun y=>by
    change (Q.mu.real univ)⁻¹ • ((d y).toReal • (1/((y:ℂ)+z))) = ((p y/Q.mu.real univ:ℝ):ℂ)/((y:ℂ)+z)
    rw [show p y=(d y).toReal from rfl]
    simp only [Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,Complex.ofReal_mul]
    ring))

private theorem lower_vertical_joint (s : ℝ) :
    Tendsto (Boundary.denominator s · 0) (𝓝[>] (0:ℝ)) (𝓝[Lower] (-(s:ℂ))) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have C : ContinuousAt (Boundary.denominator s · 0) (0:ℝ) := by unfold Boundary.denominator; fun_prop
    have P : Boundary.denominator s 0 0= -(s:ℂ) := by simp [Boundary.denominator]
    rw [←P]
    exact C.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [show ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ),0<e from self_mem_nhdsWithin] with e he
    simp [Boundary.denominator,Complex.mul_im,he]

theorem original_actual_clamped_cubic_joint_lower (S : SpectralPort ι) (M x a b δ : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S)) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let P := normalizedActualClamped Q
    let q := actualSignedCutWeight S F M x a b
    ∃ A≥0, (∀ z∈Lower, |(normalizedCubicDrive P z).im|≤A) ∧
      (∀ s : ℝ, Tendsto (fun z=>(normalizedCubicDrive P z).im)
          (𝓝[Lower] (-(s:ℂ))) (𝓝 (Real.pi*q s))) ∧
      Continuous q ∧ ∀ s, |q s|≤A/Real.pi := by
  intro Q F P q
  let p := clampedRepresentative S x a b
  let f := fun y=>p y/Q.mu.real univ
  let r : ℝ := 1/8
  have r0 : 0<r := by norm_num [r]
  have hF : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hδ hg).1
  have qMass : 0<Q.mu.real univ := by
    unfold F MixedInverse.physicalInertia at hF
    by_contra H
    have C0 : 0≤M/(32*Real.pi^2) := by positivity
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos C0 (le_of_not_gt H))) hF
  have Ueq (z : ℂ) : signedComplexResolvent P (fun _=>1) z=signedComplexResolvent volume f z :=
    actual_normalized_density_resolvent S x a b δ hx hδ hg z
  obtain ⟨B,b0,L,l0,hB,hL⟩ := actual_clamped_density_uniform_controls S M x a b δ hM hx ha hb hδ hg hv hd
  have fm : Measurable f := ((actualClampedDensity_measurable S x a b).ennreal_toReal).div_const _
  have pi : Integrable p := (spectralDensity_integrable Q).congr
    (actual_mixed_density_representative S x a b δ hx hδ hg).symm
  have fi : Integrable f := pi.div_const _
  have fw : Integrable (fun y : ℝ=>f y/(1+|y|)) := fi.abs.mono'
    (fm.div (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun y=>by
      simp only [Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity : 0≤1+|y|)]
      exact div_le_self (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg y)))
  let B' := B/Q.mu.real univ
  let L' := L/Q.mu.real univ
  have B0 : 0≤B' := div_nonneg b0 qMass.le
  have L0 : 0≤L' := div_nonneg l0 qMass.le
  have fB (y : ℝ) : |f y|≤B' := by
    unfold f B'
    rw [abs_div,abs_of_pos qMass]
    exact div_le_div_of_nonneg_right (hB y) qMass.le
  have fL (s y : ℝ) (h : |y-s|<1) : |f y-f s|≤L'*|y-s| := by
    unfold f L'
    rw [←sub_div,abs_div,abs_of_pos qMass,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hL s y h) qMass.le
  let K : ℝ≥0 := ⟨L',L0⟩
  have Lip (s : ℝ) : LipschitzOnWith K f (Icc (s-2*r) (s+2*r)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy t ht
    rw [Real.dist_eq,Real.dist_eq]
    apply fL
    rw [abs_lt]
    dsimp [r] at hy ht
    exact ⟨by linarith only [hy.1,ht.2],by linarith only [hy.2,ht.1]⟩
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun s=>
    ((Lip s).continuousOn s ⟨by linarith,by linarith⟩).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  let W := fun s : ℝ=>(PrincipalValue.principalValue f s r:ℂ)+(↑(Real.pi*f s):ℂ)*I
  have Wc : Continuous W := by
    have Rcont : Continuous (fun s=>PrincipalValue.principalValue f s r) :=
      continuous_iff_continuousAt.mpr fun s=>
        MovingPrincipalValue.principalValue_continuousAt f s r r0 fm K (Lip s) fw
    exact (Complex.continuous_ofReal.comp Rcont).add ((Complex.continuous_ofReal.comp
      (fc.const_mul Real.pi)).mul_const I)
  have JU (s : ℝ) : Tendsto (fun z=>signedComplexResolvent P (fun _=>1) z)
      (𝓝[Lower] (-(s:ℂ))) (𝓝 (W s)) := by
    have R := signed_joint_real_boundary f r s L' r0 L0 fm (fc.continuousAt) fi
      (fun a b h=>fL a b (h.trans (by norm_num [r])))
    have I' := signed_poisson_joint_boundary f B' s fm fB fc.continuousAt fw
    have H := (Complex.continuous_ofReal.continuousAt.tendsto.comp R).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp I').mul_const I)
    refine H.congr (fun z=>?_ )
    change (((signedComplexResolvent volume f z).re:ℝ):ℂ)+
      (((signedComplexResolvent volume f z).im:ℝ):ℂ)*I=_
    rw [Ueq]
    exact Complex.re_add_im _
  let Cu := 2*r*L'+r⁻¹*(∫ y : ℝ,|f y|)+Real.pi*B'
  have Ubound (z : ℂ) (hz : z∈Lower) : ‖signedComplexResolvent P (fun _=>1) z‖≤Cu := by
    rw [Ueq]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add (signed_real_uniform_short_lipschitz f r L' r0
        (fun a b h=>fL a b (h.trans (by norm_num [r]))) fm fi z hz)
        (signed_poisson_im_uniform_bound f B' fm fB fw z hz))
  have Cu0 : 0≤Cu := (norm_nonneg _).trans (Ubound (-I) (by change (-I).im<0; simp))
  let A := 3*Cu^3
  have A0 : 0≤A := by unfold A; positivity
  have LA (z : ℂ) (hz : z∈Lower) : |(normalizedCubicDrive P z).im|≤A := by
    refine (Complex.abs_im_le_norm _).trans ?_
    unfold normalizedCubicDrive A
    rw [norm_mul,norm_neg,norm_pow]
    have E : ‖(3:ℂ)‖=3 := by norm_num
    rw [E]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (Ubound z hz) 3) (by norm_num)
  have JL (s : ℝ) : Tendsto (fun z=>(normalizedCubicDrive P z).im)
      (𝓝[Lower] (-(s:ℂ))) (𝓝 ((-3*(W s)^3).im)) :=
    Complex.continuous_im.continuousAt.tendsto.comp (((JU s).pow 3).const_mul (-3:ℂ))
  have QE (s : ℝ) : (-3*(W s)^3).im=Real.pi*q s := by
    rcases le_or_gt s (4*lowest S x) with hs|hs
    · have ps : p s=0 := actual_clamped_vanishes_through_edge S x a b δ hx ha hb hδ hg hv hd s hs
      have fs : f s=0 := by unfold f; rw [ps,zero_div]
      have qs : q s=0 := (actual_cut_combination_zero_below S F M x a b s hs).1
      have E : W s = (PrincipalValue.principalValue f s r:ℂ) := by simp [W,fs]
      rw [E,qs,mul_zero]
      have E' : -3*(↑(PrincipalValue.principalValue f s r):ℂ)^3 =
          ((-3*(PrincipalValue.principalValue f s r)^3:ℝ):ℂ) := by push_cast; ring
      rw [E',Complex.ofReal_im]
    · exact tendsto_nhds_unique ((JL s).comp (lower_vertical_joint s))
        (original_actual_cubic_signed_cut_at_physical_lip S M x a b δ s hM hx ha hb hδ hg hv hd hs).1
  have JQ (s : ℝ) : Tendsto (fun z=>(normalizedCubicDrive P z).im)
      (𝓝[Lower] (-(s:ℂ))) (𝓝 (Real.pi*q s)) := QE s ▸ JL s
  refine ⟨A,A0,LA,JQ,?_,?_⟩
  · have E : q=(fun s=>(-3*(W s)^3).im/Real.pi) := by
      funext s
      rw [QE]
      field_simp [Real.pi_ne_zero]
    rw [E]
    exact (Complex.continuous_im.comp ((Wc.pow 3).const_mul (-3:ℂ))).div_const Real.pi
  · intro s
    have H := ((JQ s).comp (lower_vertical_joint s)).abs
    have hE : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ),|(normalizedCubicDrive P (Boundary.denominator s e 0)).im|≤A := by
      filter_upwards [(lower_vertical_joint s).eventually_mem self_mem_nhdsWithin] with e he
      exact LA _ he
    have H' := le_of_tendsto H hE
    rw [abs_mul,abs_of_pos Real.pi_pos] at H'
    exact (le_div_iff₀ Real.pi_pos).mpr (by simpa only [mul_comm] using H')

#print axioms actual_normalized_density_resolvent
#print axioms original_actual_clamped_cubic_joint_lower
end SAQG.Release.Section33
