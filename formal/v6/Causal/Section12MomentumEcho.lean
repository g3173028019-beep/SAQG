import Causal.Section12Heisenberg
import Causal.Section12CoherentReturn
/-! Interaction-picture kicks conjugated by the actual spectral evolution.
The input kick is Fourier multiplication by the local physical Q phase, not
a postulated BCH rule. -/
namespace SAQG.Causal.Section12
open Complex MeasureTheory Filter FourierTransform
open scoped Topology FourierTransform
noncomputable section
set_option maxHeartbeats 550000
def kickDelta (h r : ℝ):=r/(2*Real.pi*h)
def kickSpectrum (h r : ℝ) (ψ : Wave) : Wave :=
  Lp.compMeasurePreserving (fun k=> k+ -(kickDelta h r)) (measurePreserving_add_right volume _) ψ
def physicalPulse (h r t : ℝ) (ψ : Wave) :=
  fourierStep h (-t) (kickSpectrum h r (fourierStep h t ψ))

theorem fourier_kick_is_shift (h r k : ℝ) (H : h≠0) (f : ℝ→ℂ) :
    𝓕 (fun q=>chi h (r*q)*f q) k=𝓕 f (k-kickDelta h r) := by
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae;filter_upwards with q
  simp only [smul_eq_mul,chi,←mul_assoc,←Complex.exp_add,←add_mul,←Complex.ofReal_add]
  congr 3
  unfold kickDelta
  field_simp [H,Real.pi_ne_zero] <;> ring

def conjugateKick (h r t : ℝ) (f : ℝ→ℂ) (k : ℝ) :=
  chi h (t*(2*Real.pi*h*k*r-r^2/2))*f (k-kickDelta h r)

private theorem multiplier_conjugate (h r t k : ℝ) (H : h≠0) :
    phase h (-t) k*phase h t (k-kickDelta h r)=chi h (t*(2*Real.pi*h*k*r-r^2/2)) := by
  unfold phase chi kickDelta
  rw [←Complex.exp_add,←add_mul,←Complex.ofReal_add]
  congr 3
  field_simp [H,Real.pi_ne_zero] <;> ring

theorem actual_interaction_kick (h r t : ℝ) (H : h≠0) (ψ : Wave) :
    ⇑(physicalPulse h r t ψ) =ᵐ[volume] conjugateKick h r t ψ := by
  let sh:=fun k : ℝ=>k+ -(kickDelta h r)
  have M : MeasurePreserving sh volume volume:=measurePreserving_add_right _ _
  filter_upwards [fourierStep_ae h (-t) (kickSpectrum h r (fourierStep h t ψ)),
    Lp.coeFn_compMeasurePreserving (fourierStep h t ψ) M,
    M.quasiMeasurePreserving.ae (fourierStep_ae h t ψ)] with k a b d
  change (physicalPulse h r t ψ) k=_ at a
  change (kickSpectrum h r (fourierStep h t ψ)) k=(fourierStep h t ψ) (sh k) at b
  change (fourierStep h t ψ) (sh k)=_ at d
  rw [a,b,d];dsimp only [sh];rw [←mul_assoc]
  change phase h (-t) k*phase h t (k-kickDelta h r)*ψ (k-kickDelta h r)=_
  rw [multiplier_conjugate h r t k H];rfl

theorem measured_pulse_echo (h r t : ℝ) (H : h≠0) (ψ : Wave) :
   physicalPulse h r (2*t) (physicalPulse h (-2*r) t (physicalPulse h r 0 ψ))=chi h (-r^2*t)•ψ := by
  let sh (a k : ℝ):=k+ -(kickDelta h a)
  have M (a : ℝ) : MeasurePreserving (sh a) volume volume:=measurePreserving_add_right _ _
  let p:=physicalPulse h r 0 ψ;let u:=physicalPulse h (-2*r) t p
  apply Lp.ext
  filter_upwards [actual_interaction_kick h r (2*t) H u,(M r).quasiMeasurePreserving.ae (actual_interaction_kick h (-2*r) t H p),
    (M r).quasiMeasurePreserving.ae ((M (-2*r)).quasiMeasurePreserving.ae (actual_interaction_kick h r 0 H ψ)),
    Lp.coeFn_smul (chi h (-r^2*t)) ψ] with k A B D E
  change u (sh r k)=_ at B;change p (sh (-2*r) (sh r k))=_ at D
  change (physicalPulse h r (2*t) u) k=_
  rw [A,E];unfold conjugateKick;change _*u (sh r k)=_
  rw [B];unfold conjugateKick;change _*(_*p (sh (-2*r) (sh r k)))=_
  rw [D];simp only [conjugateKick,zero_mul,chi_zero,one_mul];rw [←mul_assoc,←chi_add]
  have Y : sh (-2*r) (sh r k)-kickDelta h r=k := by unfold sh kickDelta;ring
  rw [Y];change chi h _*ψ k=chi h _*ψ k;congr 2
  unfold sh kickDelta;field_simp [H,Real.pi_ne_zero] <;> ring
#print axioms fourier_kick_is_shift
#print axioms actual_interaction_kick
#print axioms measured_pulse_echo
end
end SAQG.Causal.Section12
