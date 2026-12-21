import Dynamics.RingWeakQuartet

/-! Exact weak-load individual ring image, proved for the same proper
mass as the original source curve rather than a substitute radial function. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace SAQG.Full.Dynamics.RingS2

theorem pointPressure_nat (m l : ℝ) (n : ℕ) (hm : 0 < m) (hl : 0 < l) :
    pointPressure (m^2) (n:ℤ) l =
      l^2 * ((n:ℝ)^2*windingKZero ((n:ℝ)*(m*l))) := by
  by_cases hn : n=0
  · simp [hn,pointPressure,ringRadius]
  rw [pointPressure_KZero (m^2) l n (by positivity) hl hn,Real.sqrt_sq hm.le]
  rw [show (n:ℝ)*l*m = (n:ℝ)*(m*l) by ring]
  ring

theorem weakRingImage_KOne (m l : ℝ) (n : ℕ) (hm : 0 < m) (hl : 0 < l) (hn : n ≠ 0) :
    ringImage (kineticPairHeat m hm) (n:ℤ) l =
      ((n:ℝ)*l/m)*windingKOrder 1 ((n:ℝ)*l*m) := by
  let d := (n:ℝ)*l
  have hd : 0 < d := mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) hl
  have H' := kineticProper_KOrder 0 (m^2) d (pow_pos hm 2) hd
  have H'' : ringImage (kineticPairHeat m hm) (n:ℤ) l =
      ∫ t, t^0*Real.exp (-(m^2)*t-d^2/(4*t)) ∂ringTime := by
    unfold ringImage ringImageBody kineticPairHeat pointRingHeat ringRadius
    simp only [pow_zero,one_mul,Int.cast_natCast,d,← Real.exp_add,sub_eq_add_neg]
  rw [H'',H']
  simp only [Nat.zero_add,pow_one,Real.sqrt_sq hm.le,d]
  ring

theorem windingKOne_mul_hasDeriv (y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun z => z*windingKOrder 1 z) (-y*windingKZero y) y := by
  let P := kineticPairHeat 1 (by norm_num)
  have he : (fun z => ringImage P 1 z) =ᶠ[𝓝 y] (fun z => z*windingKOrder 1 z) := by
    filter_upwards [Ioi_mem_nhds hy] with z (hz : 0 < z)
    simpa only [P,Nat.cast_one,one_mul,mul_one,div_one] using
      weakRingImage_KOne 1 z 1 (by norm_num) hz (by decide)
  have h := (ringImage_hasDeriv P 1 y hy).congr_of_eventuallyEq he.symm
  have hp : -y*ringRate P 1 y = y^2*windingKZero y := by
    rw [← ringPressureImage_eq_rate P 1 y hy]
    change pointPressure ((1:ℝ)^2) 1 y = _
    simpa only [Nat.cast_one,one_mul,mul_one,one_pow] using pointPressure_nat 1 y 1 (by norm_num) hy
  have hr : ringRate P 1 y = -y*windingKZero y := by
    apply (mul_left_cancel₀ (show -y ≠ 0 by linarith))
    rw [hp]
    ring
  rwa [hr] at h

#print axioms pointPressure_nat
#print axioms weakRingImage_KOne
#print axioms windingKOne_mul_hasDeriv
end SAQG.Full.Dynamics.RingS2
