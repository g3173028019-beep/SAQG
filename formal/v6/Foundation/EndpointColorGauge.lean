import Foundation.JoinedGaussDefect

/-! True finite fundamental gauge covariance: the amplitude transforms
on the left, the Hermitian Hamiltonian and charge by conjugation,
and the connection retains its inhomogeneous derivative term. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

noncomputable def endpointTimeGauge (G : SmoothSU3 ℝ) (K : ℝ → Mat3) (t : ℝ) : Mat3 :=
  vectorAd G t (K t) - gaugeRightCurrent G t 1

theorem vectorAd_mul_frame (G : SmoothSU3 ℝ) (t : ℝ) (A : Mat3) :
    vectorAd G t A * G.field t = G.field t * A := by
  unfold vectorAd
  rw [mul_assoc,invField_left,mul_one]

theorem rightCurrent_mul_frame (G : SmoothSU3 ℝ) (t : ℝ) :
    gaugeRightCurrent G t 1 * G.field t = dM G.field t 1 := by
  unfold gaugeRightCurrent
  rw [mul_assoc,invField_left,mul_one]

theorem endpointGauge_covariantJet (G : SmoothSU3 ℝ) (K : ℝ → Mat3) (t : ℝ)
    (ψ V : Mat3) :
    (dM G.field t 1 * ψ + G.field t * V) + endpointTimeGauge G K t * (G.field t * ψ) =
      G.field t * (V+K t*ψ) := by
  unfold endpointTimeGauge
  rw [sub_mul, ← mul_assoc (vectorAd G t (K t)), vectorAd_mul_frame,
    ← mul_assoc (gaugeRightCurrent G t 1), rightCurrent_mul_frame]
  noncomm_ring

theorem endpointGauge_ad_one (G : SmoothSU3 ℝ) (t : ℝ) : vectorAd G t 1 = 1 := by
  simp only [vectorAd,mul_one,invField_right]

theorem endpointGauge_ad_smul (G : SmoothSU3 ℝ) (t : ℝ) (a : ℂ) (R : Mat3) :
    vectorAd G t (a • R) = a • vectorAd G t R := by
  unfold vectorAd
  rw [mul_smul_comm,smul_mul_assoc]

theorem endpointColorDensity_vectorGauge (G : SmoothSU3 ℝ) (t : ℝ) (ψ : Mat3) :
    endpointColorDensity (G.field t * ψ) = vectorAd G t (endpointColorDensity ψ) := by
  unfold endpointColorDensity vectorAd invField
  rw [star_mul]
  noncomm_ring

theorem endpointColorCharge_vectorGauge (ℏ : ℝ) (G : SmoothSU3 ℝ) (t : ℝ) (ψ : Mat3) :
    endpointColorCharge ℏ (G.field t * ψ) = vectorAd G t (endpointColorCharge ℏ ψ) := by
  unfold endpointColorCharge projectTracelessColor
  rw [endpointColorDensity_vectorGauge,vectorAd_trace,vectorAd_neg,endpointGauge_ad_smul,
    vectorAd_sub,endpointGauge_ad_smul,endpointGauge_ad_one]

theorem endpointColorActionDensity_vectorGauge (ℏ : ℝ) (G : SmoothSU3 ℝ) (K : ℝ → Mat3)
    (t : ℝ) (H ψ V : Mat3) :
    endpointColorActionDensity ℏ (endpointTimeGauge G K t) (vectorAd G t H)
      (G.field t*ψ) (dM G.field t 1 * ψ + G.field t*V) =
      endpointColorActionDensity ℏ (K t) H ψ V := by
  unfold endpointColorActionDensity
  rw [endpointGauge_covariantJet,star_mul]
  have hψ : star ψ * star (G.field t) * G.field t = star ψ := by
    change star ψ * invField G t * G.field t = star ψ
    rw [mul_assoc,invField_left,mul_one]
  have hH : star ψ * star (G.field t) * vectorAd G t H * (G.field t * ψ) =
      star ψ * H * ψ := by
    calc
      _ = (star ψ * star (G.field t) * G.field t) * H * ψ := by
        rw [← mul_assoc _ (G.field t),mul_assoc _ (vectorAd G t H),vectorAd_mul_frame]
        noncomm_ring
      _ = _ := by rw [hψ]
  rw [← mul_assoc (star ψ * star (G.field t)) (G.field t),hψ,hH]

theorem endpointSchrEq_vectorGauge (ℏ : ℝ) (G : SmoothSU3 ℝ) (K : ℝ → Mat3)
    (t : ℝ) (H F : Mat3) (ψ : ℝ → Mat3)
    (h : HasDerivAt ψ (endpointSchrSkew ℏ H * ψ t - K t * ψ t + F) t) :
    HasDerivAt (fun s => G.field s*ψ s)
      (endpointSchrSkew ℏ (vectorAd G t H) * (G.field t*ψ t) -
        endpointTimeGauge G K t * (G.field t*ψ t) + G.field t*F) t := by
  have hf : HasDerivAt G.field (dM G.field t 1) t := by
    rw [dM,fderiv_apply_one_eq_deriv]
    exact (G.smooth.differentiable (by decide) t).hasDerivAt
  have hd := hf.mul h
  have he : endpointSchrSkew ℏ (vectorAd G t H) = vectorAd G t (endpointSchrSkew ℏ H) := by
    unfold endpointSchrSkew
    rw [endpointGauge_ad_smul]
  rw [he]
  convert hd using 1
  unfold endpointTimeGauge
  rw [sub_mul, ← mul_assoc (vectorAd G t (K t)), vectorAd_mul_frame,
    ← mul_assoc (gaugeRightCurrent G t 1), rightCurrent_mul_frame,
    ← mul_assoc (vectorAd G t (endpointSchrSkew ℏ H)),vectorAd_mul_frame]
  noncomm_ring

noncomputable def FiniteJoinedColorEndpoint.vectorGauge {K : ℝ → Mat3}
    (J : FiniteJoinedColorEndpoint K) (G : SmoothSU3 ℝ) :
    FiniteJoinedColorEndpoint (endpointTimeGauge G K) where
  hbar := J.hbar
  hbar_pos := J.hbar_pos
  state t := G.field t * J.state t
  H t := vectorAd G t (J.H t)
  exchange t := G.field t * J.exchange t
  connection_skew t := by
    unfold endpointTimeGauge
    rw [star_sub,vectorAd_star,J.connection_skew t,vectorAd_neg,gaugeRightCurrent_skew]
    abel
  H_hermitian t := by rw [vectorAd_star,J.H_hermitian t]
  equation t := endpointSchrEq_vectorGauge J.hbar G K t (J.H t) (J.exchange t) J.state (J.equation t)

end SAQG.Foundation.WessZumino
