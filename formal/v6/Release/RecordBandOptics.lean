import Release.PhysicalOpticalCertificate

/-! The proposed cubic tidal coupling, evaluated on the actual linear
half-line optical law. This defines a model profile, not a coherent
physical subchannel or a new crossing assumption. -/
namespace SAQG.Release.RecordBandOptics
open SAQG.Release.HalfLineOptical SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Release.MeasuredTimelike SAQG.Full.Dynamics
open Set MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 850000

def hLip (F s : ℝ) (K : ℂ) : ℂ := K / ((F:ℂ)*(-(s:ℂ)))

def uLip (F s : ℝ) (K : ℂ) : ℂ := (1-hLip F s K)/(-(s:ℂ))

def tidalCoupling (F s : ℝ) (K : ℂ) : ℝ :=
  -3*F*Complex.normSq (hLip F s K) *
    (3*(uLip F s K).re^2-(uLip F s K).im^2)

/-- The coefficient after dividing the proposed isolated spin-two optical
coefficient by the actual §34 weight πs⁶. -/
def weightedProfile (Q : PositiveShearMeasure) (p : ℝ → ℝ) (M lo s : ℝ) : ℝ :=
  let F := SAQG.Release.MixedInverse.physicalInertia Q M
  let K := fixedLip p M lo s
  let n := halfDensity p M lo s
  (tidalCoupling F s K)^2*n/(12*F^2)

def elasticProfile (Q : PositiveShearMeasure) (p : ℝ → ℝ) (M lo s : ℝ) : ℝ :=
  (Real.pi*s^6)*weightedProfile Q p M lo s

theorem elastic_weight_exact (Q : PositiveShearMeasure) (p : ℝ → ℝ) (M lo s : ℝ)
    (hs : s ≠ 0) :
    elasticProfile Q p M lo s/(Real.pi*s^6) = weightedProfile Q p M lo s := by
  unfold elasticProfile
  exact mul_div_cancel_left₀ _ (mul_ne_zero Real.pi_ne_zero (pow_ne_zero _ hs))

theorem weightedProfile_nonneg (Q : PositiveShearMeasure) (p : ℝ → ℝ) (M lo s : ℝ)
    (hn : 0 ≤ halfDensity p M lo s) : 0 ≤ weightedProfile Q p M lo s := by
  unfold weightedProfile
  positivity

theorem weightedProfile_measurable (Q : PositiveShearMeasure) (p : ℝ → ℝ)
    (hp : Measurable p) (M lo : ℝ) : Measurable (weightedProfile Q p M lo) := by
  have hK := fixedLip_measurable p hp M lo
  have hN := halfDensity_measurable p hp M lo
  have hC := Complex.continuous_ofReal.measurable
  let F := SAQG.Release.MixedInverse.physicalInertia Q M
  have hS : Measurable (fun s : ℝ => (-(s:ℂ))) := (hC.comp measurable_id).neg
  have hH : Measurable (fun s => hLip F s (fixedLip p M lo s)) :=
    hK.div (measurable_const.mul hS)
  have hU : Measurable (fun s => uLip F s (fixedLip p M lo s)) :=
    (measurable_const.sub hH).div hS
  have hHsq := Complex.continuous_normSq.measurable.comp hH
  have hURe := Complex.continuous_re.measurable.comp hU
  have hUIm := Complex.continuous_im.measurable.comp hU
  have hg : Measurable (fun s => tidalCoupling F s (fixedLip p M lo s)) :=
    (measurable_const.mul hHsq).mul ((measurable_const.mul (hURe.pow_const 2)).sub (hUIm.pow_const 2))
  exact ((hg.pow_const 2).mul hN).div_const _

theorem inertia_copy_scale (Q : PositiveShearMeasure) (M : ℝ) :
    SAQG.Release.MixedInverse.physicalInertia Q M =
      M*SAQG.Release.MixedInverse.physicalInertia Q 1 := by
  unfold SAQG.Release.MixedInverse.physicalInertia
  ring

theorem fixedLip_copy_scale (p : ℝ → ℝ) (M lo s : ℝ) :
    fixedLip p M lo s = (M:ℂ)*fixedLip p 1 lo s := by
  unfold fixedLip pairLipValue
  push_cast
  ring

theorem halfDensity_copy_scale (p : ℝ → ℝ) (M lo s : ℝ) (hM : 0 < M) :
    halfDensity p M lo s = halfDensity p 1 lo s/M := by
  by_cases hs : lo < s
  · rw [halfDensity,ite_eq_left hs,halfDensity,ite_eq_left hs,fixedLip_copy_scale]
    unfold opticalOfLip
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.normSq_mul,Complex.normSq_ofReal]
    by_cases hK : fixedLip p 1 lo s = 0
    · simp [hK]
    · field_simp [hM.ne',Real.pi_ne_zero,(Complex.normSq_pos.mpr hK).ne']
  · simp [halfDensity,hs]

theorem tidalCoupling_copy_scale (F s M : ℝ) (K : ℂ) (hM : M ≠ 0) :
    tidalCoupling (M*F) s ((M:ℂ)*K) = M*tidalCoupling F s K := by
  have hMo : (M:ℂ) ≠ 0 := by exact_mod_cast hM
  have hH : hLip (M*F) s ((M:ℂ)*K) = hLip F s K := by
    unfold hLip
    push_cast
    rw [mul_assoc, mul_div_mul_left _ _ hMo]
  have hU : uLip (M*F) s ((M:ℂ)*K) = uLip F s K := by unfold uLip; rw [hH]
  unfold tidalCoupling
  rw [hH,hU]
  ring

/-- The isolated chosen tidal profile has exact inverse copy scaling, for
fixed physical aperture, masses, and clamped law. This does not assert
that the actual measured coherent channel has this profile. -/
theorem weightedProfile_copy_scale (Q : PositiveShearMeasure) (p : ℝ → ℝ)
    (M lo s : ℝ) (hM : 0 < M) :
    weightedProfile Q p M lo s = weightedProfile Q p 1 lo s/M := by
  unfold weightedProfile
  dsimp only
  rw [inertia_copy_scale Q M,fixedLip_copy_scale p M lo s,
    tidalCoupling_copy_scale _ _ M _ hM.ne',halfDensity_copy_scale p M lo s hM]
  by_cases hF : SAQG.Release.MixedInverse.physicalInertia Q 1 = 0
  · simp [hF]
  · field_simp [hM.ne',hF]


/-- The formula from the optical discontinuity, without division of
distributions. The actual model supplies n>0 above the cut threshold.
The coupling remains the manuscript's extra cubic hypothesis. -/
theorem cubic_coupling_readout (F s : ℝ) (K : ℂ)
    (hF : 0 < F) (hs : 0 < s) (hK : K ≠ 0) (hn : 0 < opticalOfLip K) :
    tidalCoupling F s K = -3*((uLip F s K)^3).im/(Real.pi*opticalOfLip K) := by
  have hN : Complex.normSq K ≠ 0 := (Complex.normSq_pos.mpr hK).ne'
  have hHC : hLip F s K = K*((-(F*s):ℝ)⁻¹:ℝ) := by
    unfold hLip
    rw [show (F:ℂ)*(-(s:ℂ)) = ((-(F*s):ℝ):ℂ) by push_cast; ring]
    rw [div_eq_mul_inv,Complex.ofReal_inv]
  have hU : (uLip F s K).im = -K.im/(F*s^2) := by
    unfold uLip
    rw [hHC,div_eq_mul_inv,← Complex.ofReal_neg,← Complex.ofReal_inv]
    simp only [Complex.mul_im,Complex.one_im,Complex.sub_im,
      Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,zero_sub]
    field_simp [hF.ne',hs.ne']
  have hHN : Complex.normSq (hLip F s K) = Complex.normSq K/(F^2*s^2) := by
    rw [hHC,Complex.normSq_mul,Complex.normSq_ofReal]
    field_simp [hF.ne',hs.ne']
  have hIm : ((uLip F s K)^3).im =
      (uLip F s K).im * (3*(uLip F s K).re^2-(uLip F s K).im^2) := by
    simp only [pow_succ,pow_zero,one_mul,Complex.mul_im,Complex.mul_re]
    ring
  unfold tidalCoupling
  apply (eq_div_iff (mul_ne_zero Real.pi_ne_zero hn.ne')).2
  rw [hIm,hHN,hU]
  unfold opticalOfLip
  field_simp [hF.ne',hs.ne',hN,Real.pi_ne_zero]

#print axioms elastic_weight_exact
#print axioms weightedProfile_measurable
#print axioms weightedProfile_copy_scale
#print axioms cubic_coupling_readout
end
end SAQG.Release.RecordBandOptics
