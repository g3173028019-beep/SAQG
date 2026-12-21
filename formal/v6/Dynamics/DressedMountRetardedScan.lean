import Dynamics.DressedMountCanonicalFlow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Original §18.09 mounted scan. The causal oscillator impulse is
calculated first; its absolutely integrable upper-plane transform
and the nonresonant boundary are subsequent claims. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Set MeasureTheory Filter Matrix SAQG.Quantum
open scoped Matrix Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1500000

def mountOscillatorImpulseTail (Ω s : ℝ) : ℝ := Ω*Real.sin (Ω*s)

def actualMountCausalImpulse (Ω s : ℝ) : ℝ :=
  if 0<s then mountOscillatorImpulseTail Ω s else 0

theorem mounted_impulse_origin_and_differential_equation (Ω : ℝ) :
    let g := mountOscillatorImpulseTail Ω
    g 0=0 ∧ deriv g 0=Ω^2 ∧ ∀ s,deriv (deriv g) s+Ω^2*g s=0 := by
  intro g
  have hL (s : ℝ) : HasDerivAt (fun u : ℝ => Ω*u) Ω s := by
    simpa only [one_mul,mul_one] using (hasDerivAt_id' s).const_mul Ω
  have hD (s : ℝ) : HasDerivAt g (Ω*(Real.cos (Ω*s)*Ω)) s :=
    (hL s).sin.const_mul Ω
  have hD' : deriv g=(fun s => Ω*(Real.cos (Ω*s)*Ω)) := funext (fun s => (hD s).deriv)
  refine ⟨by simp [g,mountOscillatorImpulseTail],?_,?_⟩
  · rw [hD']; simp [pow_two]
  · intro s
    rw [hD',(((hL s).cos.mul_const Ω).const_mul Ω).deriv]
    unfold g mountOscillatorImpulseTail
    ring

theorem mounted_impulse_zero_before_drive (Ω s : ℝ) (hs : s≤0) :
    actualMountCausalImpulse Ω s=0 := by simp [actualMountCausalImpulse,not_lt.mpr hs]

def causalMountedScanGain (Ω : ℝ) (z : ℂ) : ℂ :=
  ∫ s : ℝ in Ioi 0, (actualMountCausalImpulse Ω s:ℂ)*
    Complex.exp ((Complex.I*z)*(s:ℂ))

private theorem mounted_scan_upper_nonresonant (Ω : ℝ) (z : ℂ) (hz : 0<z.im) :
    (Ω:ℂ)^2-z^2≠0 := by
  have hm : (Ω:ℂ)-z≠0 := by
    intro h
    have hh := congrArg Complex.im h
    simp [Complex.sub_im] at hh
    linarith
  have hp : (Ω:ℂ)+z≠0 := by
    intro h
    have hh := congrArg Complex.im h
    simp [Complex.add_im] at hh
    linarith
  rw [show (Ω:ℂ)^2-z^2=((Ω:ℂ)-z)*((Ω:ℂ)+z) by ring]
  exact mul_ne_zero hm hp

private theorem mounted_impulse_exponential_split (Ω : ℝ) (z : ℂ) {s : ℝ} (hs : 0<s) :
    (actualMountCausalImpulse Ω s:ℂ)*Complex.exp ((Complex.I*z)*(s:ℂ))=
      ((Ω:ℂ)*Complex.I/2)*(Complex.exp ((Complex.I*(z-(Ω:ℂ)))*(s:ℂ))-
      Complex.exp ((Complex.I*(z+(Ω:ℂ)))*(s:ℂ))) := by
  rw [actualMountCausalImpulse,ite_eq_left hs,mountOscillatorImpulseTail,Complex.ofReal_mul,
    Complex.ofReal_sin,Complex.ofReal_mul,Complex.sin]
  rw [show Complex.I*(z-(Ω:ℂ))*(s:ℂ)= -((Ω:ℂ)*(s:ℂ))*Complex.I+(Complex.I*z)*(s:ℂ) by ring,
      show Complex.I*(z+(Ω:ℂ))*(s:ℂ)= ((Ω:ℂ)*(s:ℂ))*Complex.I+(Complex.I*z)*(s:ℂ) by ring,
      Complex.exp_add,Complex.exp_add]
  ring

theorem actual_mounted_causal_transfer_upper_plane (Ω : ℝ) (z : ℂ) (hz : 0<z.im) :
    IntegrableOn (fun s : ℝ => (actualMountCausalImpulse Ω s:ℂ)*
      Complex.exp ((Complex.I*z)*(s:ℂ))) (Ioi 0) ∧
    causalMountedScanGain Ω z=mountedHarmonicTransfer Ω z := by
  let A := Complex.I*(z-(Ω:ℂ))
  let B := Complex.I*(z+(Ω:ℂ))
  have hA : A.re<0 := by unfold A; simpa [Complex.mul_re,Complex.sub_im] using neg_lt_zero.mpr hz
  have hB : B.re<0 := by unfold B; simpa [Complex.mul_re,Complex.add_im] using neg_lt_zero.mpr hz
  have hiA := integrableOn_exp_mul_complex_Ioi hA (0:ℝ)
  have hiB := integrableOn_exp_mul_complex_Ioi hB (0:ℝ)
  have hEA : A≠0 := by intro h; simp [h] at hA
  have hEB : B≠0 := by intro h; simp [h] at hB
  have hv : (fun s : ℝ => (actualMountCausalImpulse Ω s:ℂ)*
      Complex.exp ((Complex.I*z)*(s:ℂ))) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun s : ℝ => ((Ω:ℂ)*Complex.I/2)*(Complex.exp (A*s)-Complex.exp (B*s))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mounted_impulse_exponential_split Ω z hs
  refine ⟨((hiA.sub hiB).const_mul ((Ω:ℂ)*Complex.I/2)).congr hv.symm,?_⟩
  unfold causalMountedScanGain mountedHarmonicTransfer
  rw [integral_congr_ae hv,integral_const_mul,integral_sub hiA hiB,
    integral_exp_mul_complex_Ioi hA 0,integral_exp_mul_complex_Ioi hB 0]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  have hAB : A*B=(Ω:ℂ)^2-z^2 := by
    calc
      _ = Complex.I^2*(z^2-(Ω:ℂ)^2) := by unfold A B; ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hf : (-1:ℂ)/A-(-1:ℂ)/B=(A-B)/(A*B) := by
    field_simp [hEA,hEB]
    ring
  rw [hf,←mul_div_assoc,←hAB]
  congr 1
  have hab : A-B= -2*(Ω:ℂ)*Complex.I := by unfold A B; ring
  rw [hab]
  calc
    _ = -((Ω:ℂ)^2)*Complex.I^2 := by ring
    _ = _ := by rw [Complex.I_sq]; ring

private theorem mounted_scan_rational_continuousAt (Ω : ℝ) (z : ℂ)
    (hn : (Ω:ℂ)^2-z^2≠0) : ContinuousAt (mountedHarmonicTransfer Ω) z := by
  change ContinuousAt (fun w : ℂ => (Ω:ℂ)^2/((Ω:ℂ)^2-w^2)) z
  have hc : ContinuousAt (fun _ : ℂ => (Ω:ℂ)^2) z := continuousAt_const
  have hi : ContinuousAt (id : ℂ→ℂ) z := continuousAt_id
  have hp : ContinuousAt (fun w : ℂ => w^2) z := hi.pow 2
  have hDen : ContinuousAt (fun w : ℂ => (Ω:ℂ)^2-w^2) z := hc.sub hp
  exact hc.div₀ hDen hn

theorem actual_mounted_causal_transfer_nonresonant_boundary (Ω ω : ℝ) (h : Ω^2≠ω^2) :
    Tendsto (fun η : ℝ => causalMountedScanGain Ω ((ω:ℂ)+Complex.I*(η:ℂ)))
      (nhdsWithin (0:ℝ) (Ioi (0:ℝ))) (𝓝 (mountedHarmonicTransfer Ω (ω:ℂ))) := by
  let z : ℝ→ℂ := fun η => (ω:ℂ)+Complex.I*(η:ℂ)
  have hη : ContinuousAt (fun η : ℝ => (η:ℂ)) (0:ℝ) := Complex.continuous_ofReal.continuousAt
  have hC : ContinuousAt z (0:ℝ) := continuousAt_const.add (hη.const_mul Complex.I)
  have h0 : z 0=(ω:ℂ) := by simp [z]
  have hZ : Tendsto z (nhdsWithin (0:ℝ) (Ioi (0:ℝ))) (𝓝 (ω:ℂ)) := by
    rw [←h0]
    exact hC.tendsto.mono_left nhdsWithin_le_nhds
  have hn : (Ω:ℂ)^2-(ω:ℂ)^2≠0 := by
    have h' : (Ω:ℂ)^2 ≠ (ω:ℂ)^2 := by exact_mod_cast h
    exact sub_ne_zero.mpr h'
  have hLim := (mounted_scan_rational_continuousAt Ω (ω:ℂ) hn).tendsto.comp hZ
  apply hLim.congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hi : 0<(z η).im := by
    simpa only [z,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,zero_mul,one_mul,zero_add] using (show 0<η from hη)
  exact (actual_mounted_causal_transfer_upper_plane Ω _ hi).2.symm

def mountedHarmonicTrajectory (z c : ℂ) (t : ℝ) : ℂ :=
  Complex.exp ((-Complex.I*z)*(t:ℂ))*c

private theorem mounted_harmonic_hasDeriv (z c : ℂ) (t : ℝ) :
    HasDerivAt (mountedHarmonicTrajectory z c) (mountedHarmonicTrajectory z ((-Complex.I*z)*c) t) t := by
  have hCast : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
    simpa only [Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_one] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)
  have h := ((hCast.const_mul (-Complex.I*z)).cexp).mul_const c
  change HasDerivAt (fun s : ℝ => Complex.exp ((-Complex.I*z)*(s:ℂ))*c)
    (Complex.exp ((-Complex.I*z)*(t:ℂ))*((-Complex.I*z)*c)) t
  simpa only [mul_one,mul_assoc] using h

private theorem mounted_harmonic_acceleration (z c : ℂ) (t : ℝ) :
    deriv (deriv (mountedHarmonicTrajectory z c)) t=
      mountedHarmonicTrajectory z ((-z^2)*c) t := by
  have h : deriv (mountedHarmonicTrajectory z c)=
      mountedHarmonicTrajectory z ((-Complex.I*z)*c) := funext (fun s => (mounted_harmonic_hasDeriv z c s).deriv)
  rw [h,(mounted_harmonic_hasDeriv z ((-Complex.I*z)*c) t).deriv]
  congr 1
  calc
    _ = Complex.I^2*z^2*c := by ring
    _ = _ := by rw [Complex.I_sq]; ring

theorem mounted_actual_frequency_scan (I κ Ω : ℝ) (hI : I≠0) (hκ : κ=I*Ω^2)
    (z f : ℂ) (hn : (Ω:ℂ)^2-z^2≠0) :
    let y := mountedHarmonicTransfer Ω z*f
    (∀ t : ℝ, (I:ℂ)*deriv (deriv (mountedHarmonicTrajectory z y)) t +
      (κ:ℂ)*(mountedHarmonicTrajectory z y t-mountedHarmonicTrajectory z f t)=0) ∧
    (∀ u : ℂ, (∀ t : ℝ, (I:ℂ)*deriv (deriv (mountedHarmonicTrajectory z u)) t +
      (κ:ℂ)*(mountedHarmonicTrajectory z u t-mountedHarmonicTrajectory z f t)=0) → u=y) := by
  intro y
  have hIc : (I:ℂ)≠0 := by exact_mod_cast hI
  have hk : (κ:ℂ)=(I:ℂ)*(Ω:ℂ)^2 := by exact_mod_cast hκ
  have hprod : ((Ω:ℂ)^2-z^2)*y=(Ω:ℂ)^2*f := by
    unfold y mountedHarmonicTransfer
    field_simp [hn]
  constructor
  · intro t
    rw [mounted_harmonic_acceleration,mountedHarmonicTrajectory,mountedHarmonicTrajectory,
      mountedHarmonicTrajectory,hk]
    linear_combination ((I:ℂ)*Complex.exp ((-Complex.I*z)*(t:ℂ)))*hprod
  · intro u hu
    specialize hu 0
    rw [mounted_harmonic_acceleration] at hu
    simp only [mountedHarmonicTrajectory,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,hk] at hu
    have h : ((Ω:ℂ)^2-z^2)*u=(Ω:ℂ)^2*f := by
      apply mul_left_cancel₀ hIc
      linear_combination hu
    exact mul_left_cancel₀ hn (h.trans hprod.symm)

theorem original_actual_signed_port_causal_scan {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SpectralPort ι) (x a b : ℝ) (dr : Fin 3→ℝ) (i : ι×Copy) (j : Copy)
    (I κ Ω : ℝ) (hI : I≠0) (hκ : κ=I*Ω^2) (z : ℂ) (hz : 0<z.im) :
    let V := fun t : ℝ => actualDressedOctetPort S (x+t*dr 0) (a+t*dr 1) (b+t*dr 2)
    let f := (deriv V 0 i j:ℂ)
    let y := causalMountedScanGain Ω z*f
    HasDerivAt V (deriv V 0) 0 ∧
      ∀ t : ℝ, (I:ℂ)*deriv (deriv (mountedHarmonicTrajectory z y)) t +
        (κ:ℂ)*(mountedHarmonicTrajectory z y t-mountedHarmonicTrajectory z f t)=0 := by
  intro V f y
  refine ⟨actual_port_scan_tangent_at_signed_setting S x a b dr,?_⟩
  unfold y
  rw [(actual_mounted_causal_transfer_upper_plane Ω z hz).2]
  exact (mounted_actual_frequency_scan I κ Ω hI hκ z f (mounted_scan_upper_nonresonant Ω z hz)).1

#print axioms mounted_impulse_origin_and_differential_equation
#print axioms mounted_impulse_zero_before_drive
#print axioms actual_mounted_causal_transfer_upper_plane
#print axioms actual_mounted_causal_transfer_nonresonant_boundary
#print axioms mounted_actual_frequency_scan
#print axioms original_actual_signed_port_causal_scan
end SAQG.Full.Dynamics
