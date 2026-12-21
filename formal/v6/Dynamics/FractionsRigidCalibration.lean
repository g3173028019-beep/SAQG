import Dynamics.FractionsSpinPreparation
import Dynamics.LoadedPair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! §19's rigid-control chiral phase and the true moving preparation
remain distinct. The derivative is the actual pseudoscalar component
of a fixed magnitude; the four conditional axes and area produce the
one-shear coefficient without assigning a coherent triplet. -/
namespace SAQG.Full.Dynamics.Fractions
open Matrix SAQG.Full.Dynamics SAQG.Quantum
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000

def rigidPseudoscalarMass (z Q h : ℝ) : ℝ :=
  Real.sqrt z*Real.sin (h*Q/Real.sqrt z)

def rigidScalarMass (z Q h : ℝ) : ℝ :=
  Real.sqrt z*Real.cos (h*Q/Real.sqrt z)

theorem rigid_chiralFixedMassSquared (z Q h : ℝ) (hz : 0≤z) :
    (rigidScalarMass z Q h)^2+(rigidPseudoscalarMass z Q h)^2=z := by
  have hP := Real.sin_sq_add_cos_sq (h*Q/Real.sqrt z)
  unfold rigidScalarMass rigidPseudoscalarMass
  calc
    _=(Real.sqrt z)^2*((Real.sin (h*Q/Real.sqrt z))^2+
      (Real.cos (h*Q/Real.sqrt z))^2) := by ring
    _=z := by rw [hP,mul_one,Real.sq_sqrt hz]

theorem rigid_pseudoscalar_vertex_derivative (z Q : ℝ) (hz : 0<z) :
    HasDerivAt (rigidPseudoscalarMass z Q) Q 0 := by
  have hN := (Real.sqrt_pos.mpr hz).ne'
  have hPhase : HasDerivAt (fun h : ℝ => h*Q/Real.sqrt z) (Q/Real.sqrt z) 0 := by
    simpa only [id_eq,one_mul] using
      ((hasDerivAt_id (0:ℝ)).mul_const Q).div_const (Real.sqrt z)
  have h := hPhase.sin.const_mul (Real.sqrt z)
  have hv : Real.sqrt z*(Real.cos ((0:ℝ)*Q/Real.sqrt z)*(Q/Real.sqrt z))=Q := by
    rw [zero_mul,zero_div,Real.cos_zero,one_mul,←mul_div_assoc,mul_div_cancel_left₀ _ hN]
  change HasDerivAt (rigidPseudoscalarMass z Q)
    (Real.sqrt z*(Real.cos ((0:ℝ)*Q/Real.sqrt z)*(Q/Real.sqrt z))) 0 at h
  rw [hv] at h
  exact h

def rigidSpokeVertex (a b L φ : ℝ) (j : Fin 4) : ℝ :=
  Real.sqrt (a*b)*L*(Real.cos (fourSpokeAngle φ j)*Real.sin (fourSpokeAngle φ j))

theorem calibrated_four_spoke_vertex (M a b L φ : ℝ) (ha : 0≤a) (hb : 0≤b) (hL : L≠0) :
    M*((∑ j : Fin 4,rigidSpokeVertex a b L φ j^2)/4)/(Real.pi*L^2)=M*a*b/(8*Real.pi) := by
  have hE (j : Fin 4) : rigidSpokeVertex a b L φ j^2=
      (a*b*L^2)*(Real.cos (fourSpokeAngle φ j)*Real.sin (fourSpokeAngle φ j))^2 := by
    unfold rigidSpokeVertex
    rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg ha hb)]
  simp_rw [hE,←Finset.mul_sum,mul_div_assoc]
  rw [conditional_four_spoke_shear]
  field_simp [hL,Real.pi_ne_zero]

private def spokeFourier (n φ : ℝ) (j : Fin 4) : ℂ :=
  Complex.exp (((n*fourSpokeAngle φ j:ℝ):ℂ)*Complex.I)

private theorem spokeFourier_shift (n φ : ℝ) (j k : Fin 4)
    (h : n*fourSpokeAngle φ j=n*fourSpokeAngle φ k+Real.pi) :
    spokeFourier n φ j=-spokeFourier n φ k := by
  unfold spokeFourier
  rw [h,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]

theorem conditional_four_spoke_fourier (φ : ℝ) :
    (∑ j : Fin 4,spokeFourier 2 φ j)=0 ∧ (∑ j : Fin 4,spokeFourier 4 φ j)=0 := by
  constructor
  · rw [Fin.sum_univ_four,spokeFourier_shift 2 φ 2 0 (by norm_num [fourSpokeAngle]; ring),
      spokeFourier_shift 2 φ 3 1 (by norm_num [fourSpokeAngle]; ring)]
    ring
  · rw [Fin.sum_univ_four,spokeFourier_shift 4 φ 1 0 (by norm_num [fourSpokeAngle]; ring),
      spokeFourier_shift 4 φ 3 2 (by norm_num [fourSpokeAngle]; ring)]
    ring

theorem directed_cardinals_zero :
    (∑ j : Fin 4,(Real.cos ((j.val:ℝ)*Real.pi/2)*Real.sin ((j.val:ℝ)*Real.pi/2))^2)/4=0 := by
  have h (j : Fin 4) :
      (Real.cos ((j.val:ℝ)*Real.pi/2)*Real.sin ((j.val:ℝ)*Real.pi/2))^2=0 := by
    have hA : 2*((j.val:ℝ)*Real.pi/2)=(j.val:ℝ)*Real.pi := by ring
    have hS := Real.sin_two_mul ((j.val:ℝ)*Real.pi/2)
    rw [hA,Real.sin_nat_mul_pi] at hS
    have hZ : Real.cos ((j.val:ℝ)*Real.pi/2)*Real.sin ((j.val:ℝ)*Real.pi/2)=0 := by
      nlinarith only [hS]
    rw [hZ,zero_pow (by norm_num : (2:ℕ)≠0)]
  simp_rw [h,Finset.sum_const_zero,zero_div]

theorem isotropic_unscaled_transverse_weight (S : ℝ) :
    ((1-(2*S-1)^2)^2)/8=2*S^2*(1-S)^2 := by ring

theorem same_domain_mode_cancellation {K : Type} [Fintype K] (energy : K→ℝ) :
    (∑ k,(-energy k+(energy k/2+energy k/2)))=0 := by
  apply Finset.sum_eq_zero
  intro k _
  ring

def movingSpinPreparedMass {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : SpectralPort ι) {NA NB : ℕ} (x a b : ℝ)
    (k : Fin (NA+1)×Fin (NB+1)) : Matrix ι ι ℝ :=
  loadedSquaredMass P (x+a*symmetricExposure k.1+b*symmetricExposure k.2)

theorem movingSpinPreparedMass_posDef {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : SpectralPort ι) {NA NB : ℕ} (x a b : ℝ) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b)
    (k : Fin (NA+1)×Fin (NB+1)) :
    (movingSpinPreparedMass P x a b k).PosDef := by
  unfold movingSpinPreparedMass
  apply loaded_posDef
  exact add_nonneg (add_nonneg hx (mul_nonneg ha (symmetricExposure_is_strict k.1).1.le))
    (mul_nonneg hb (symmetricExposure_is_strict k.2).1.le)

#print axioms rigid_chiralFixedMassSquared
#print axioms rigid_pseudoscalar_vertex_derivative
#print axioms calibrated_four_spoke_vertex
#print axioms conditional_four_spoke_fourier
#print axioms directed_cardinals_zero
#print axioms isotropic_unscaled_transverse_weight
#print axioms same_domain_mode_cancellation
#print axioms movingSpinPreparedMass_posDef
end
end SAQG.Full.Dynamics.Fractions
