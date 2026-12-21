import Release.ScalarRetardedOscillator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Unit retarded impulse identity in Fourier modes. Both integrations
by parts are checked against the actual sinc modes, including zero
frequency. Temporal compact test data eliminate the right endpoint. -/
namespace SAQG.Release.ScalarRetardedOscillator
open MeasureTheory Set
open scoped Interval Topology
noncomputable section

theorem sine_weak_green (ω T : ℝ)
    (φ φ₁ φ₂ : ℝ→ℝ) (H₁ : ∀ t, HasDerivAt φ (φ₁ t) t)
    (H₂ : ∀ t, HasDerivAt φ₁ (φ₂ t) t)
    (hc₂ : Continuous φ₂) (hv : φ T=0) (hv₁ : φ₁ T=0) :
    (∫ t in 0..T, sine ω t*(φ₂ t+ω^2*φ t)) = φ 0 := by
  let u := sine ω
  let u₁ := fun t => Real.cos (ω*t)
  let u₂ := fun t => -(ω^2)*u t
  have Hu₁ : ∀ t, HasDerivAt u (u₁ t) t := sine_differentiates ω
  have Hu₂ : ∀ t, HasDerivAt u₁ (u₂ t) t := by
    have he : u₁ = deriv u := funext fun t => (Hu₁ t).deriv.symm
    rw [he]
    exact sine_second_order ω
  have cu : Continuous u := continuous_iff_continuousAt.mpr (fun t => (Hu₁ t).continuousAt)
  have cu₁ : Continuous u₁ := continuous_iff_continuousAt.mpr (fun t => (Hu₂ t).continuousAt)
  have cu₂ : Continuous u₂ := continuous_const.mul cu
  have cφ : Continuous φ := continuous_iff_continuousAt.mpr (fun t => (H₁ t).continuousAt)
  have cφ₁ : Continuous φ₁ := continuous_iff_continuousAt.mpr (fun t => (H₂ t).continuousAt)
  have hA : (∫ t in 0..T, u₁ t*φ₁ t + u t*φ₂ t)=0 := by
    simpa [hv₁,u,sine] using
      intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
        cu.continuousOn cφ₁.continuousOn (fun t _ => Hu₁ t) (fun t _ => H₂ t)
        (cu₁.intervalIntegrable 0 T) (hc₂.intervalIntegrable 0 T)
  have hB : (∫ t in 0..T, u₂ t*φ t + u₁ t*φ₁ t)=-(φ 0) := by
    simpa [hv,u₁] using
      intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
        cu₁.continuousOn cφ.continuousOn (fun t _ => Hu₂ t) (fun t _ => H₁ t)
        (cu₂.intervalIntegrable 0 T) (cφ₁.intervalIntegrable 0 T)
  calc
    _ = ∫ t in 0..T, (u₁ t*φ₁ t+u t*φ₂ t)-(u₂ t*φ t+u₁ t*φ₁ t) := by
      congr 1
      funext t
      change u t*(φ₂ t+ω^2*φ t)=_
      dsimp [u₂]
      ring
    _ = φ 0 := by
      have A : IntervalIntegrable (fun t => u₁ t*φ₁ t+u t*φ₂ t) volume 0 T :=
        ((cu₁.mul cφ₁).add (cu.mul hc₂)).intervalIntegrable 0 T
      have B : IntervalIntegrable (fun t => u₂ t*φ t+u₁ t*φ₁ t) volume 0 T :=
        ((cu₂.mul cφ).add (cu₁.mul cφ₁)).intervalIntegrable 0 T
      rw [intervalIntegral.integral_sub A B,hA,hB,zero_sub,neg_neg]

theorem retarded_weak_green (p massSq T : ℝ) (hmass : 0≤massSq) (hT : 0≤T)
    (φ φ₁ φ₂ : ℝ→ℝ) (H₁ : ∀ t, HasDerivAt φ (φ₁ t) t)
    (H₂ : ∀ t, HasDerivAt φ₁ (φ₂ t) t)
    (hc₂ : Continuous φ₂) (hv : φ T=0) (hv₁ : φ₁ T=0) :
    (∫ t in 0..T, retarded p massSq t*(φ₂ t+(p^2+massSq)*φ t)) = φ 0 := by
  rw [intervalIntegral.integral_congr_Ioo_of_le hT
    (g := fun t => sine (Real.sqrt (p^2+massSq)) t*(φ₂ t+(p^2+massSq)*φ t))
    (fun t ht => by simp [retarded,max_eq_left (show 0<t from ht.1).le])]
  have H := sine_weak_green (Real.sqrt (p^2+massSq)) T φ φ₁ φ₂ H₁ H₂ hc₂ hv hv₁
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg p) hmass)] at H
  exact H

#print axioms retarded_weak_green
end
end SAQG.Release.ScalarRetardedOscillator
