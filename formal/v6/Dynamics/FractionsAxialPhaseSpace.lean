import Dynamics.FractionsAxialSpectrum
import Dynamics.OrderedUnequalSpinTrace
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The physical one-channel axial density in equation (exp:finite).
On the equal-mass opposite-momentum branch, the original §17 Dirac
trace cancels the two relativistic one-particle energy denominators.
The remaining two-sign momentum measure pushes forward to the exact
inverse-square-root density in the positive frequency. This does not
replace finite periodic momentum sums by an integral. -/
namespace SAQG.Full.Dynamics.Fractions
open Set MeasureTheory Matrix SAQG.Full.Dynamics
noncomputable section
set_option maxHeartbeats 1250000

def axialEnergy (z k : ℝ) : ℝ := 2*Real.sqrt (z+k^2)
def inverseAxialMomentum (z ω : ℝ) : ℝ := Real.sqrt (ω^2/4-z)

private theorem invMomentum_radicand_pos (z ω : ℝ) (hz : 0<z)
    (hw : 2*Real.sqrt z<ω) : 0<ω^2/4-z := by
  have hZ := Real.sqrt_pos.mpr hz
  have hSq := Real.sq_sqrt hz.le
  have hP := mul_pos (sub_pos.mpr hw)
    (show 0<ω+2*Real.sqrt z from by linarith)
  nlinarith only [hSq,hP]

private theorem axial_on_shell_inverse (z ω : ℝ) (hz : 0<z)
    (hw : 2*Real.sqrt z<ω) :
    axialEnergy z (inverseAxialMomentum z ω)=ω := by
  have hr := invMomentum_radicand_pos z ω hz hw
  have hω : 0<ω := lt_trans (by positivity [Real.sqrt_pos.mpr hz]) hw
  unfold axialEnergy inverseAxialMomentum
  rw [Real.sq_sqrt hr.le,show z+(ω^2/4-z)=ω^2/4 by ring,
    Real.sqrt_div' _ (by norm_num : (0:ℝ)≤4),
    Real.sqrt_sq_eq_abs,abs_of_pos hω,show Real.sqrt 4=2 by norm_num]
  ring

private theorem inverseAxialMomentum_image (z : ℝ) (hz : 0<z) :
    inverseAxialMomentum z '' Ioi (2*Real.sqrt z)=Ioi (0:ℝ) := by
  ext k
  constructor
  · rintro ⟨ω,hω,rfl⟩
    exact Real.sqrt_pos.mpr (invMomentum_radicand_pos z ω hz hω)
  · intro hk
    have hK : 0<k := hk
    have hLT : z<z+k^2 := by nlinarith only [sq_pos_of_pos hK]
    have h2 : (0:ℝ)<2 := by norm_num
    refine ⟨axialEnergy z k,mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hz.le hLT) h2,?_⟩
    unfold axialEnergy inverseAxialMomentum
    rw [mul_pow,Real.sq_sqrt (by positivity : 0≤z+k^2),
      show (2:ℝ)^2*(z+k^2)/4-z=k^2 by ring,Real.sqrt_sq_eq_abs,abs_of_pos hK]

private def invAxialDerivative (z ω : ℝ) : ℝ := ω/(4*inverseAxialMomentum z ω)

private theorem inverseAxialMomentum_derivative (z ω : ℝ) (hz : 0<z)
    (hw : 2*Real.sqrt z<ω) :
    HasDerivAt (inverseAxialMomentum z) (invAxialDerivative z ω) ω := by
  have hr := invMomentum_radicand_pos z ω hz hw
  have hp : HasDerivAt (fun t : ℝ => t^2) (2*ω) ω := by
    simpa [id] using (hasDerivAt_id ω).fun_pow 2
  have ha : HasDerivAt (fun t : ℝ => t^2/4-z) (ω/2) ω := by
    have h := (hp.div_const 4).sub_const z
    rw [show (2*ω)/4=ω/2 by ring] at h
    exact h
  have he : (ω/2)/(2*Real.sqrt (ω^2/4-z))=invAxialDerivative z ω := by
    unfold invAxialDerivative inverseAxialMomentum
    rw [div_div,show 2*(2*Real.sqrt (ω^2/4-z))=4*Real.sqrt (ω^2/4-z) by ring]
  have h := ha.sqrt hr.ne'
  change HasDerivAt (inverseAxialMomentum z) ((ω/2)/(2*Real.sqrt (ω^2/4-z))) ω at h
  rw [he] at h
  exact h

private theorem exact_axial_jacobian (z ω : ℝ) (hz : 0<z)
    (hw : 2*Real.sqrt z<ω) :
    rigidAxialLine z (ω^2)=2*invAxialDerivative z ω := by
  have hh := invMomentum_radicand_pos z ω hz hw
  have hω : 0<ω := lt_trans (by positivity [Real.sqrt_pos.mpr hz]) hw
  have hGt : 4*z<ω^2 := by linarith only [hh]
  have hSq : 1-4*z/ω^2=4*(ω^2/4-z)/ω^2 := by field_simp
  rw [rigidAxialLine,ite_eq_left hGt,hSq,Real.sqrt_div' _ (sq_nonneg _),
      Real.sqrt_mul (show (0:ℝ)≤4 by norm_num),Real.sqrt_sq_eq_abs,abs_of_pos hω,
      show Real.sqrt 4=2 by norm_num]
  unfold invAxialDerivative inverseAxialMomentum
  field_simp [(Real.sqrt_pos.mpr hh).ne',hω.ne']
  ring

theorem original_rigid_axial_positive_frequency_pushforward (z : ℝ) (hz : 0<z) (ψ : ℝ→ℝ) :
    (∫ k in Ioi (0:ℝ),2*ψ (axialEnergy z k))=
      ∫ ω in Ioi (2*Real.sqrt z),rigidAxialLine z (ω^2)*ψ ω := by
  have hd (ω : ℝ) (hω : ω∈Ioi (2*Real.sqrt z)) :
      HasDerivWithinAt (inverseAxialMomentum z) (invAxialDerivative z ω) (Ioi (2*Real.sqrt z)) ω :=
    (inverseAxialMomentum_derivative z ω hz hω).hasDerivWithinAt
  have hinj : InjOn (inverseAxialMomentum z) (Ioi (2*Real.sqrt z)) := by
    intro x hx y hy h
    rw [←axial_on_shell_inverse z x hz hx,←axial_on_shell_inverse z y hz hy,h]
  rw [←inverseAxialMomentum_image z hz,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro ω hω
  have hr := invMomentum_radicand_pos z ω hz hω
  have hωs : 2*Real.sqrt z<ω := hω
  have hω' := (mul_pos (show (0:ℝ)<2 by norm_num) (Real.sqrt_pos.mpr hz)).trans hωs
  have hJ : 0 < invAxialDerivative z ω := by
    unfold invAxialDerivative inverseAxialMomentum
    exact div_pos hω' (mul_pos (by norm_num) (Real.sqrt_pos.mpr hr))
  change abs (invAxialDerivative z ω) * (2*ψ (axialEnergy z (inverseAxialMomentum z ω)))=
    rigidAxialLine z (ω^2)*ψ ω
  rw [abs_of_pos hJ,axial_on_shell_inverse z ω hz hω,exact_axial_jacobian z ω hz hω]
  ring

theorem original_equal_mass_pseudoscalar_weight (z k Q : ℝ) (hz : 0<z) :
    let E := Real.sqrt (z+k^2)
    let m := Real.sqrt z
    let T := (Matrix.trace ((shearDiracSlash E k+(m:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      shearDiracPseudoscalar *
      (shearDiracSlash E (-k)-(m:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      shearDiracPseudoscalar)).re
    Q^2*T/(4*E^2)=Q^2 := by
  intro E m T
  have hE : 0<E := Real.sqrt_pos.mpr (by positivity)
  have hM : E^2-k^2=m^2 := by
    unfold E m
    rw [Real.sq_sqrt (by positivity : 0≤z+k^2),Real.sq_sqrt hz.le]
    ring
  have hM' : E^2-(-k)^2=m^2 := by simpa only [neg_sq] using hM
  have he : T=4*E^2 := by
    unfold T
    rw [ordered_pseudoscalar_spin_trace E k E (-k) m m hM hM']
    ring
  rw [he,mul_div_cancel_right₀ _ (by positivity : 4*E^2≠0)]

theorem original_equal_mass_rigid_axial_density (z Q : ℝ) (hz : 0<z) (ψ : ℝ→ℝ) :
    (∫ k in Ioi (0:ℝ),2*Q^2*ψ (axialEnergy z k))=
      ∫ ω in Ioi (2*Real.sqrt z),Q^2*rigidAxialLine z (ω^2)*ψ ω := by
  have h := congrArg (fun t : ℝ => Q^2*t) (original_rigid_axial_positive_frequency_pushforward z hz ψ)
  rw [←integral_const_mul,←integral_const_mul] at h
  simpa only [←mul_assoc,mul_comm (Q^2) 2] using h

#print axioms original_rigid_axial_positive_frequency_pushforward
#print axioms original_equal_mass_pseudoscalar_weight
#print axioms original_equal_mass_rigid_axial_density
end
end SAQG.Full.Dynamics.Fractions
