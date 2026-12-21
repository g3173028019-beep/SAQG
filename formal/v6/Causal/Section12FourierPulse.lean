import Causal.Section12MomentumEcho
/-! Fourier transform extends the actual local phase kick to translation on
every L² input, not just formally on a differentiable test function. -/
namespace SAQG.Causal.Section12
open MeasureTheory Complex Filter FourierTransform SchwartzMap
open scoped Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 600000
private theorem inverse_shift (h r q : ℝ) (H : h≠0) (f : ℝ→ℂ) :
    𝓕⁻ (fun k=>f (k-kickDelta h r)) q=chi h (r*q)*𝓕⁻ f q := by
  rw [Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
  let d:=kickDelta h r
  let g:=fun k : ℝ=>cexp ((-2*Real.pi*k*(-q):ℝ)*I)*f (k-d)
  change (∫ k : ℝ,g k)=_
  rw [←integral_add_right_eq_self g d,←integral_const_mul]
  apply integral_congr_ae;filter_upwards with k
  dsimp only [g];rw [add_sub_cancel_right]
  simp only [smul_eq_mul,←mul_assoc]
  congr 1
  unfold chi;rw [←Complex.exp_add,←add_mul,←Complex.ofReal_add]
  congr 3;unfold d kickDelta;field_simp [H,Real.pi_ne_zero] <;> ring

private theorem local_add (h r : ℝ) (f g : Wave) :
    hilbertImpulse h (impulsive r 0) (f-g)=hilbertImpulse h (impulsive r 0) f-hilbertImpulse h (impulsive r 0) g := by
  let w:=impulsive r 0
  have M:= (measurePreserving_add_right (volume:Measure ℝ) w.pShift).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [hilbertImpulse_ae h w (f-g),hilbertImpulse_ae h w f,hilbertImpulse_ae h w g,
    M.ae (Lp.coeFn_sub f g),Lp.coeFn_sub (hilbertImpulse h w f) (hilbertImpulse h w g)] with x a b c d e
  rw [a,e];change _=hilbertImpulse h w f x-hilbertImpulse h w g x;rw [b,c]
  unfold onWave;rw [d];simp only [Pi.sub_apply,mul_sub]

theorem zero_kick_inverse_Fourier (h r : ℝ) (H : h≠0) (f : Wave) :
    𝓕⁻ (kickSpectrum h r f)=hilbertImpulse h (impulsive r 0) (𝓕⁻ f) := by
  let sh:=fun k : ℝ=>k+ -(kickDelta h r)
  have M : MeasurePreserving sh volume volume:=measurePreserving_add_right _ _
  let P:=fun v : Wave=>𝓕⁻ (kickSpectrum h r v)=hilbertImpulse h (impulsive r 0) (𝓕⁻ v)
  apply DenseRange.induction_on (p:=P) (SchwartzMap.denseRange_toLpCLM (p:=2) ENNReal.ofNat_ne_top) f
  · apply isClosed_eq
    · exact continuous_fourierInv.comp ((Lp.compMeasurePreservingₗᵢ ℂ sh M (E:=ℂ) (p:=2)).continuous)
    · have I : Isometry (hilbertImpulse h (impulsive r 0)) := by
        apply Isometry.of_dist_eq;intro a b;rw [dist_eq_norm,dist_eq_norm,←local_add,hilbertImpulse_norm]
      exact I.continuous.comp continuous_fourierInv
  intro u;change 𝓕⁻ (kickSpectrum h r (u.toLp 2))=hilbertImpulse h (impulsive r 0) (𝓕⁻ (u.toLp 2))
  let v:=u.compSubConstCLM ℂ (kickDelta h r)
  have E : kickSpectrum h r (u.toLp 2)=v.toLp 2 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (u.toLp 2) M,M.quasiMeasurePreserving.ae (u.coeFn_toLp two_ne_zero volume),
      v.coeFn_toLp two_ne_zero volume] with x a b c
    change (u.toLp 2 volume : Wave) (sh x)=u (sh x) at b;change (kickSpectrum h r (u.toLp 2) x)=_ at a
    rw [a,c];exact b
  rw [E,SchwartzMap.toLp_fourierInv_eq,SchwartzMap.toLp_fourierInv_eq]
  apply Lp.ext
  filter_upwards [(𝓕⁻ v).coeFn_toLp two_ne_zero volume,(𝓕⁻ u).coeFn_toLp two_ne_zero volume,
    hilbertImpulse_ae h (impulsive r 0) ((𝓕⁻ u).toLp 2)] with x e b c
  rw [e,c];simp only [onWave,opPhase,impulsive,mul_zero,div_zero,zero_div,add_zero,zero_add,b]
  rw [congrFun (SchwartzMap.fourierInv_coe v) x,congrFun (SchwartzMap.fourierInv_coe u) x]
  exact inverse_shift h r x H u

theorem zero_kick_fourier (h r : ℝ) (H : h≠0) (f : Wave) :
    𝓕 (hilbertImpulse h (impulsive r 0) f)=kickSpectrum h r (𝓕 f) := by
  have E:=zero_kick_inverse_Fourier h r H (𝓕 f);rw [fourierInv_fourier_eq] at E;rw [←E,fourier_fourierInv_eq]

def nativeQPulse (h r t : ℝ) (f : Wave) :=
  reducedUnitary h (-t) (hilbertImpulse h (impulsive r 0) (reducedUnitary h t f))
private theorem unitary_Fourier (h t : ℝ) (f : Wave) :
    𝓕 (reducedUnitary h t f)=fourierStep h t (𝓕 f) := (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _
theorem actual_position_pulse (h r t : ℝ) (H : h≠0) (f : Wave) :
    𝓕 (nativeQPulse h r t f)=physicalPulse h r t (𝓕 f) := by
  unfold nativeQPulse physicalPulse;rw [unitary_Fourier,zero_kick_fourier h r H,unitary_Fourier]

theorem actual_return_on_all_Q_waves (h r t : ℝ) (H : h≠0) (f : Wave) :
    nativeQPulse h r (2*t) (nativeQPulse h (-2*r) t (nativeQPulse h r 0 f))=chi h (-r^2*t)•f := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  change 𝓕 (_ : Wave)=𝓕 (_ : Wave)
  rw [actual_position_pulse _ _ _ H,actual_position_pulse _ _ _ H,actual_position_pulse _ _ _ H,measured_pulse_echo _ _ _ H,fourier_smul]
#print axioms zero_kick_inverse_Fourier
#print axioms zero_kick_fourier
#print axioms actual_position_pulse
#print axioms actual_return_on_all_Q_waves
end
end SAQG.Causal.Section12
