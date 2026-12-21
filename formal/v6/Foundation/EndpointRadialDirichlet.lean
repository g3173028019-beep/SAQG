import Foundation.EndpointBesselFirstRoot
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! §4.04. Exact weighted Dirichlet estimate on real radial slices,
with an actual literal Bessel J₀ ground-state transform. In particular
the r=0 endpoint is handled by true vanishing flux, not removed. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
namespace SAQG.Foundation.EndpointRadialDirichlet
open Set MeasureTheory
open EndpointBesselFirstRoot
noncomputable section

def besselPhi (k r : ℝ) : ℝ := Jzero (k*r)
def besselQ (k r : ℝ) : ℝ := -k * Jone (k*r)
def besselA (k r : ℝ) : ℝ := besselFlux (k*r)

theorem besselPhi_hasDeriv (k r : ℝ) : HasDerivAt (besselPhi k) (besselQ k r) r := by
  have h := (Jzero_derivative_all (k*r)).comp r ((hasDerivAt_id r).const_mul k)
  convert h using 1
  · rfl
  · unfold besselQ; ring

theorem besselA_hasDeriv (k r : ℝ) : HasDerivAt (besselA k) (-k^2*r*besselPhi k r) r := by
  have h := (besselFlux_derivative (k*r)).comp r ((hasDerivAt_id r).const_mul k)
  convert h using 1
  · rfl
  · unfold besselPhi; ring

theorem besselA_weighted (k r : ℝ) : besselA k r = r*besselQ k r := by
  unfold besselA besselFlux besselQ
  ring

theorem besselPhi_pos_before_zero {j k b : ℝ} (hk : 0<k) (_hb : 0≤b) (hkb : k*b<j)
    (H : ∀ x : ℝ, 0<x → x<j → 0<Jzero x) :
    ∀ r∈Icc 0 b, 0<besselPhi k r := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with h | h
  · simp [besselPhi,←h]
  · exact H _ (mul_pos hk h) ((mul_le_mul_of_nonneg_left hr.2 hk.le).trans_lt hkb)

theorem actual_bessel_weighted_ground_state (k b : ℝ) (hb : 0≤b)
    (p : ∀ r∈Icc 0 b, 0<besselPhi k r) (f : ℝ→ℝ) (F : ContDiff ℝ 1 f) (fb : f b=0) :
    k^2*(∫ r in 0..b,r*(f r)^2) ≤ ∫ r in 0..b,r*(deriv f r)^2 := by
  let φ := besselPhi k
  let q := besselQ k
  let A := besselA k
  let B := fun r=>A r/φ r*(f r)^2
  let L := fun r=>r*(deriv f r)^2
  let R := fun r=>r*(f r)^2
  let S := fun r=>r*(deriv f r-q r/φ r*f r)^2
  have cf : Continuous f := F.continuous
  have cd : Continuous (deriv f) := F.continuous_deriv_one
  have cφ : Continuous φ := Jzero_continuous.comp (continuous_const.mul continuous_id)
  have cq : Continuous q := continuous_const.mul (Jone_continuous.comp (continuous_const.mul continuous_id))
  have y (r : ℝ) (hr : r∈Icc 0 b) : HasDerivAt B (L r-k^2*R r-S r) r := by
    have d := (F.differentiable (by norm_num) r).hasDerivAt
    have z := (((besselA_hasDeriv k r).div (besselPhi_hasDeriv k r) (p r hr).ne').mul (d.pow 2))
    have zEq : ((-k^2*r*φ r*φ r-A r*q r)/(φ r)^2)*(f r)^2+
        A r/φ r*(2*(f r)^1*deriv f r)=L r-k^2*R r-S r := by
      dsimp only [L,R,S]
      rw [show A r=r*q r from besselA_weighted k r]
      have nφ : φ r≠0 := (p r hr).ne'
      field_simp [nφ]
      ring
    convert z using 1
    · exact zEq.symm
  have iL : IntervalIntegrable L volume 0 b := (continuous_id.mul (cd.pow 2)).intervalIntegrable 0 b
  have iR : IntervalIntegrable R volume 0 b := (continuous_id.mul (cf.pow 2)).intervalIntegrable 0 b
  have iS : IntervalIntegrable S volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    exact continuous_id.continuousOn.mul
      ((cd.continuousOn.sub
        ((cq.continuousOn.div cφ.continuousOn (fun r hr=>(p r hr).ne')).mul cf.continuousOn)).pow 2)
  have iKr : IntervalIntegrable (fun r=>k^2*R r) volume 0 b := iR.const_mul _
  have z : ∫ r in 0..b,L r-k^2*R r-S r = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx=>y x (uIcc_of_le hb ▸ hx)) ((iL.sub iKr).sub iS)]
    simp [B,A,besselA,besselFlux,fb]
  have sPos : 0≤∫ r in 0..b,S r :=
    intervalIntegral.integral_nonneg hb (fun r hr=>mul_nonneg hr.1 (sq_nonneg _))
  rw [intervalIntegral.integral_sub (iL.sub iKr) iS,intervalIntegral.integral_sub iL iKr,
    intervalIntegral.integral_const_mul] at z
  change k^2*(∫ r in 0..b,R r)≤∫ r in 0..b,L r
  linarith

#print axioms besselPhi_hasDeriv
#print axioms besselA_hasDeriv
#print axioms actual_bessel_weighted_ground_state
end
end SAQG.Foundation.EndpointRadialDirichlet
