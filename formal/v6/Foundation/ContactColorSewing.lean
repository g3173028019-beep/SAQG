import Foundation.ContactColorTorque
import Foundation.JoinedGaussDefect

/-! A selected closed fundamental/dual color contact has actual
individual transfer but no total diagonal charge production.
Joining it to actual gauged compact-strip Ward currents gives the
full signed cut law; a non-balanced net source requires additional
physical boundary/carrier dynamics. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

structure StationaryColorCap (K : ℝ → Mat3) where
  hbar : ℝ
  hbar_pos : 0 < hbar
  core : ℝ
  gap : ℝ
  gap_pos : 0 < gap
  state : ℝ → Mat3
  velocity : ℝ → Mat3
  motion : ∀ t, HasDerivAt state (velocity t) t
  connection_skew : ∀ t, star (K t) = -K t
  stationary : ∀ t : ℝ, ∀ η W : Mat3,
    deriv (fun s : ℝ => capColorAction hbar core gap (K t)
      (state t+s • η) (velocity t+s • W)) 0 =
        endpointStateCornerRate hbar (state t) (velocity t) η W

variable {K : ℝ → Mat3}

noncomputable def StationaryColorCap.charge (C : StationaryColorCap K) (t : ℝ) : Mat3 :=
  capDiagonalCharge C.hbar (C.state t)

theorem StationaryColorCap.charge_derivative (C : StationaryColorCap K) (t : ℝ) :
    HasDerivAt C.charge (-comm (K t) (C.charge t)) t :=
  capColor_diagonal_momentum C.hbar C.core C.gap (ne_of_gt C.hbar_pos) C.state t
    (K t) (C.velocity t) (C.connection_skew t) (C.motion t)
    ((capColorEuler_vanishes_iff C.hbar C.core C.gap _ _ _ (C.connection_skew t)).mp
      (C.stationary t))

noncomputable def joinedCapGaussDefect {ι : Type*} [Fintype ι] (D : ι → JoinedColorStrip K)
    (C : StationaryColorCap K) (t : ℝ) : Mat3 :=
  (∑ i, (D i).charge t) + C.charge t

noncomputable def joinedCapOutward {ι : Type*} [Fintype ι] (D : ι → JoinedColorStrip K)
    (t : ℝ) : Mat3 :=
  joinedCutIncoming D t + joinedCutExterior D t + joinedCutFrameResidue D t

/-- The closed cap is not a charge sink. The strip equations used
here may be the actual compact/WZ field equations via
`actualOnShellJoinedColorStrip` or the variable-auxiliary version. -/
theorem joinedCapGaussDefect_derivative {ι : Type*} [Fintype ι]
    (D : ι → JoinedColorStrip K) (C : StationaryColorCap K) (t : ℝ) :
    HasDerivAt (joinedCapGaussDefect D C)
      (-joinedCapOutward D t - comm (K t) (joinedCapGaussDefect D C t)) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (D i).charge_derivative t)
  have hcomm : (∑ i, comm (K t) ((D i).charge t)) = comm (K t) (∑ i, (D i).charge t) := by
    change (∑ i, stripCommCLM (K t) ((D i).charge t)) = stripCommCLM (K t) (∑ i, (D i).charge t)
    rw [map_sum]
  simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib,hcomm] at hsum
  have h := hsum.add (C.charge_derivative t)
  unfold joinedCapGaussDefect joinedCapOutward joinedCutIncoming joinedCutExterior joinedCutFrameResidue
  rw [comm_add_right_noether]
  convert h using 1
  abel

theorem joinedCapGaussDefect_in_frame {ι : Type*} [Fintype ι]
    (D : ι → JoinedColorStrip K) (C : StationaryColorCap K)
    (G : SmoothSU3 ℝ) (hG : IsSharedTimeTransport G K) (t : ℝ) :
    HasDerivAt (fun s => vectorAd G s (joinedCapGaussDefect D C s))
      (vectorAd G t (-joinedCapOutward D t)) t := by
  let Q := joinedCapGaussDefect D C
  have hQ := joinedCapGaussDefect_derivative D C t
  have hF := vectorAd_differentiable G hQ.differentiableAt
  have he : deriv (fun y => vectorAd G y (Q y)) t = vectorAd G t (-joinedCapOutward D t) := by
    rw [← fderiv_apply_one_eq_deriv]
    change dM (fun y => vectorAd G y (Q y)) t 1 = _
    have hD : dM Q t 1 = -joinedCapOutward D t-comm (K t) (Q t) := by
      rw [dM,fderiv_apply_one_eq_deriv,hQ.deriv]
    rw [vectorAd_derivative G Q t 1 hQ.differentiableAt,hD,hG t,vectorAd_sub,
      ← vectorAd_comm,sub_add_cancel]
  rw [← he]
  exact hF.hasDerivAt

theorem joinedCapGaussDefect_integrated {ι : Type*} [Fintype ι]
    (D : ι → JoinedColorStrip K) (C : StationaryColorCap K)
    (G : SmoothSU3 ℝ) (hG : IsSharedTimeTransport G K) (a b : ℝ)
    (hF : IntervalIntegrable (fun s => vectorAd G s (-joinedCapOutward D s)) volume a b) :
    (∫ s in a..b, vectorAd G s (-joinedCapOutward D s)) =
      vectorAd G b (joinedCapGaussDefect D C b) - vectorAd G a (joinedCapGaussDefect D C a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun t => vectorAd G t (joinedCapGaussDefect D C t))
    (f' := fun t => vectorAd G t (-joinedCapOutward D t))
    (fun t _ => joinedCapGaussDefect_in_frame D C G hG t) hF

theorem joinedCapGaussDefect_zero_iff_balanced {ι : Type*} [Fintype ι]
    (D : ι → JoinedColorStrip K) (C : StationaryColorCap K)
    (G : SmoothSU3 ℝ) (hG : IsSharedTimeTransport G K)
    (t₀ : ℝ) (h₀ : joinedCapGaussDefect D C t₀ = 0) :
    (∀ t, joinedCapGaussDefect D C t = 0) ↔ (∀ t, joinedCapOutward D t = 0) := by
  constructor
  · intro hz t
    have h := joinedCapGaussDefect_derivative D C t
    have he : joinedCapGaussDefect D C = fun _ => 0 := funext hz
    rw [he,comm,mul_zero,zero_mul,sub_zero,sub_zero] at h
    exact neg_eq_zero.mp (h.unique (hasDerivAt_const t 0))
  · intro hz t
    have h (s : ℝ) : HasDerivAt (fun x => vectorAd G x (joinedCapGaussDefect D C x)) 0 s := by
      simpa [hz s,vectorAd] using joinedCapGaussDefect_in_frame D C G hG s
    have he := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t t₀
    rw [h₀,show vectorAd G t₀ 0 = 0 by simp [vectorAd]] at he
    calc
      joinedCapGaussDefect D C t =
        vectorAd (inverseGauge G) t (vectorAd G t (joinedCapGaussDefect D C t)) :=
        (vectorAd_inverse_cancel' G t _).symm
      _ = 0 := by rw [he]; simp [vectorAd]

theorem joinedCapGaussDefect_zero_iff_matched_flux {ι : Type*} [Fintype ι]
    (D : ι → JoinedColorStrip K) (C : StationaryColorCap K)
    (G : SmoothSU3 ℝ) (hG : IsSharedTimeTransport G K)
    (t₀ : ℝ) (h₀ : joinedCapGaussDefect D C t₀ = 0)
    (hExt : ∀ t, joinedCutExterior D t = 0) (hFrame : ∀ t, joinedCutFrameResidue D t = 0) :
    (∀ t, joinedCapGaussDefect D C t = 0) ↔ (∀ t, joinedCutIncoming D t = 0) := by
  rw [joinedCapGaussDefect_zero_iff_balanced D C G hG t₀ h₀]
  simp only [joinedCapOutward,hExt,hFrame,add_zero]

end SAQG.Foundation.WessZumino
