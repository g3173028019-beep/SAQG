import Foundation.EndpointColorTransport

/-! The source's finite first-order endpoint action, varied in the
actual state jet. The free covariant Schrödinger equation is an
Euler equation, not a postulate in this finite specialization.
No coupling to incoming continuum flux is inferred from the free
endpoint term by itself. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino ComplexOrder
namespace SAQG.Foundation.WessZumino

noncomputable def endpointRealPair (P Q : Mat3) : ℝ := (Matrix.trace (star P * Q)).re

theorem endpointRealPair_symm (P Q : Mat3) : endpointRealPair P Q = endpointRealPair Q P := by
  have h : star (Matrix.trace (star P * Q)) = Matrix.trace (star Q * P) := by
    rw [← Matrix.trace_conjTranspose,← Matrix.star_eq_conjTranspose,star_mul,star_star]
  simpa [endpointRealPair] using congrArg Complex.re h

theorem endpointRealPair_mul_leftAdjoint (P Q A : Mat3) :
    endpointRealPair P (A*Q) = endpointRealPair (star A * P) Q := by
  unfold endpointRealPair
  rw [star_mul,star_star,mul_assoc]

theorem endpointRealPair_complex_adj (P Q : Mat3) (c : ℂ) :
    endpointRealPair P (c • Q) = endpointRealPair (star c • P) Q := by
  unfold endpointRealPair
  rw [star_smul,star_star,smul_mul_assoc,mul_smul_comm]

theorem endpointRealPair_sub_right (P Q R : Mat3) :
    endpointRealPair P (Q-R) = endpointRealPair P Q-endpointRealPair P R := by
  simp [endpointRealPair,mul_sub,Matrix.trace_sub,Complex.sub_re]

theorem endpointRealPair_add_right (P Q R : Mat3) :
    endpointRealPair P (Q+R) = endpointRealPair P Q+endpointRealPair P R := by
  simp [endpointRealPair,mul_add,Matrix.trace_add,Complex.add_re]

theorem endpointRealPair_neg_left (P Q : Mat3) :
    endpointRealPair (-P) Q = -endpointRealPair P Q := by
  simp [endpointRealPair]

theorem endpointRealPair_self_zero (P : Mat3) (h : endpointRealPair P P = 0) : P = 0 := by
  let z := Matrix.trace (star P * P)
  have hR : z.re = 0 := h
  have hI : z.im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    change star (Matrix.trace (star P * P)) = Matrix.trace (star P * P)
    rw [← Matrix.trace_conjTranspose,← Matrix.star_eq_conjTranspose,star_mul,star_star]
  have hz : z = 0 := Complex.ext hR hI
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz

noncomputable def endpointEulerResidual (ℏ : ℝ) (K H ψ V : Mat3) : Mat3 :=
  endpointScale ℏ • (V+K*ψ)-H*ψ

theorem endpointColorActionDensity_pair (ℏ : ℝ) (K H ψ V : Mat3) :
    endpointColorActionDensity ℏ K H ψ V =
      endpointRealPair ψ (endpointEulerResidual ℏ K H ψ V) := by
  unfold endpointColorActionDensity endpointRealPair endpointEulerResidual
  rw [mul_sub,mul_smul_comm,← mul_assoc]

theorem endpointColorActionDensity_state_variation (ℏ : ℝ)
    (K H ψ V η W : Mat3) :
    HasDerivAt (fun s : ℝ => endpointColorActionDensity ℏ K H (ψ+s • η) (V+s • W))
      (endpointRealPair η (endpointEulerResidual ℏ K H ψ V) +
        endpointRealPair ψ (endpointEulerResidual ℏ K H η W)) 0 := by
  have hψ : HasDerivAt (fun s : ℝ => ψ+s • η) η 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const η).const_add ψ
  have hV : HasDerivAt (fun s : ℝ => V+s • W) W 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const W).const_add V
  have hK : HasDerivAt (fun s : ℝ => K*(ψ+s • η)) (K*η) 0 := hψ.const_mul K
  have hH : HasDerivAt (fun s : ℝ => H*(ψ+s • η)) (H*η) 0 := hψ.const_mul H
  have hres : HasDerivAt (fun s : ℝ => endpointEulerResidual ℏ K H (ψ+s • η) (V+s • W))
      (endpointEulerResidual ℏ K H η W) 0 := ((hV.add hK).const_smul (endpointScale ℏ)).sub hH
  have hstar : HasDerivAt (fun s : ℝ => star (ψ+s • η)) (star η) 0 :=
    daggerCLM.hasFDerivAt.comp_hasDerivAt 0 hψ
  have hmul := hstar.mul hres
  have htr := (Complex.reCLM.comp traceCLM).hasFDerivAt.comp_hasDerivAt 0 hmul
  simp only [endpointColorActionDensity_pair]
  change HasDerivAt (fun s => (Matrix.trace (star (ψ+s • η) *
    endpointEulerResidual ℏ K H (ψ+s • η) (V+s • W))).re) _ 0
  convert htr using 1
  · funext s
    rfl
  · change _ = (Matrix.trace (star η * endpointEulerResidual ℏ K H (ψ+(0:ℝ) • η) (V+(0:ℝ) • W) +
        star (ψ+(0:ℝ) • η) * endpointEulerResidual ℏ K H η W)).re
    simp only [zero_smul,add_zero,Matrix.trace_add,Complex.add_re,endpointRealPair]

noncomputable def endpointStateCornerRate (ℏ : ℝ) (ψ V η W : Mat3) : ℝ :=
  endpointRealPair V (endpointScale ℏ • η) + endpointRealPair ψ (endpointScale ℏ • W)

theorem endpointColorEuler_split (ℏ : ℝ) (K H ψ V η W : Mat3)
    (hK : star K = -K) (hH : star H = H) :
    endpointRealPair η (endpointEulerResidual ℏ K H ψ V) +
      endpointRealPair ψ (endpointEulerResidual ℏ K H η W) =
    2*endpointRealPair η (endpointEulerResidual ℏ K H ψ V) +
      endpointStateCornerRate ℏ ψ V η W := by
  have hσ : star (endpointScale ℏ) = -endpointScale ℏ := by simp [endpointScale]
  have hAnti (P Q : Mat3) : endpointRealPair P (endpointScale ℏ • Q) =
      -endpointRealPair Q (endpointScale ℏ • P) := by
    rw [endpointRealPair_complex_adj,hσ,neg_smul,endpointRealPair_neg_left,
      endpointRealPair_symm (endpointScale ℏ • P) Q]
  have hMass : endpointRealPair ψ (H*η) = endpointRealPair η (H*ψ) := by
    rw [endpointRealPair_mul_leftAdjoint,hH,endpointRealPair_symm (H*ψ) η]
  have hGauge : endpointRealPair ψ (endpointScale ℏ • (K*η)) =
      endpointRealPair η (endpointScale ℏ • (K*ψ)) := by
    rw [← mul_smul_comm,endpointRealPair_mul_leftAdjoint,hK,neg_mul,endpointRealPair_neg_left,hAnti,neg_neg]
  simp only [endpointEulerResidual,endpointStateCornerRate,smul_add,endpointRealPair_sub_right,
    endpointRealPair_add_right,hMass,hGauge]
  rw [hAnti V η]
  ring

theorem endpointColorEuler_corner_hasDerivAt (ℏ : ℝ) {ψ η : ℝ → Mat3} {V W : Mat3} {t : ℝ}
    (hψ : HasDerivAt ψ V t) (hη : HasDerivAt η W t) :
    HasDerivAt (fun s => endpointRealPair (ψ s) (endpointScale ℏ • η s))
      (endpointStateCornerRate ℏ (ψ t) V (η t) W) t := by
  have hstar : HasDerivAt (fun s => star (ψ s)) (star V) t :=
    daggerCLM.hasFDerivAt.comp_hasDerivAt t hψ
  have hm := hstar.mul (hη.const_smul (endpointScale ℏ))
  have htr := (Complex.reCLM.comp traceCLM).hasFDerivAt.comp_hasDerivAt t hm
  convert htr using 1
  · funext s
    rfl
  · change _ = (Matrix.trace (star V * (endpointScale ℏ • η t) +
        star (ψ t) * (endpointScale ℏ • W))).re
    simp only [endpointStateCornerRate,endpointRealPair,Matrix.trace_add,Complex.add_re]

theorem endpointColorEuler_vanishes_iff (ℏ : ℝ) (K H ψ V : Mat3)
    (hK : star K = -K) (hH : star H = H) :
    (∀ η W : Mat3,
      deriv (fun s : ℝ => endpointColorActionDensity ℏ K H (ψ+s • η) (V+s • W)) 0
        = endpointStateCornerRate ℏ ψ V η W) ↔
    endpointEulerResidual ℏ K H ψ V = 0 := by
  constructor
  · intro h
    let R := endpointEulerResidual ℏ K H ψ V
    have he := h R 0
    rw [(endpointColorActionDensity_state_variation ℏ K H ψ V R 0).deriv,
      endpointColorEuler_split ℏ K H ψ V R 0 hK hH] at he
    apply endpointRealPair_self_zero
    change 2*endpointRealPair R R + _ = _ at he
    linarith
  · intro h η W
    rw [(endpointColorActionDensity_state_variation ℏ K H ψ V η W).deriv,
      endpointColorEuler_split ℏ K H ψ V η W hK hH,h]
    simp [endpointRealPair]

theorem endpointSchrEq_of_endpointEulerResidual (ℏ : ℝ) (hbar : ℏ ≠ 0)
    (K H ψ V : Mat3) (hR : endpointEulerResidual ℏ K H ψ V = 0) :
    V = endpointSchrSkew ℏ H * ψ - K*ψ := by
  have hi : endpointScale ℏ ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hbar)
  have hInv : (endpointScale ℏ)⁻¹ = -Complex.I / (ℏ : ℂ) := by
    have hh : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbar
    apply inv_eq_of_mul_eq_one_right
    unfold endpointScale
    calc
      _ = Complex.I * ((-Complex.I / (ℏ : ℂ)) * (ℏ : ℂ)) := by ring
      _ = 1 := by rw [div_mul_cancel₀ _ hh,mul_neg,Complex.I_mul_I,neg_neg]
  have h := congrArg (fun M : Mat3 => (endpointScale ℏ)⁻¹ • M) (sub_eq_zero.mp hR)
  change (endpointScale ℏ)⁻¹ • (endpointScale ℏ • (V+K*ψ)) =
    (endpointScale ℏ)⁻¹ • (H*ψ) at h
  rw [smul_smul,inv_mul_cancel₀ hi,one_smul,hInv,← smul_mul_assoc] at h
  exact (eq_sub_iff_add_eq).2 h

end SAQG.Foundation.WessZumino
