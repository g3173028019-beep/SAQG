import Dynamics.MovingShearWatsonLimit
import Dynamics.MovingShearWatsonWeight

/-! Interface to the literal same-window smooth divided difference:
each A_k is an ordinary smooth coefficient after removing the explicit
fractional factor. No integrability/singular derivative of the measured
oscillatory integral is installed as a premise. -/
noncomputable section
open MeasureTheory Set Filter Topology Asymptotics
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace SAQG.Full.Dynamics.Section30.Watson

def weightedOrder (N k : ℕ) : ℝ := (N:ℝ)-1/2-k

theorem smoothed_weighted_ladder_asymptotic
    (n : ℕ) (f : ℝ → ℂ) (coef : ℂ)
    (A dA : ℕ → ℝ → ℂ) (C : ℝ) (hC : 0≤C)
    (hsub : ∀ x>0, f x = coef*dampedModel n x+weightedPower (weightedOrder (n+1) 0) (A 0) x)
    (hlad : ∀ k≤n+1, ∀ x>0, HasDerivAt (A k) (dA k x) x)
    (hstep : ∀ k≤n+1, ∀ x>0,
      A (k+1) x = (weightedOrder (n+1) k:ℂ)*A k x+(x:ℂ)*dA k x)
    (hcont : ContinuousOn (A (n+2)) (Ioi 0))
    (hs : ∀ k≤n+2, ∀ x∈Ioc 0 1, ‖A k x‖≤C)
    (ht : ∀ k≤n+2, ∀ x≥1, ‖A k x‖≤C*x^(-((n:ℝ)+3))) :
    (fun T : ℝ => oscillatoryHalfline T 0 f -
      coef*momentScale n*(Real.sqrt Real.pi:ℂ)*printedPhase n*((T^(-(n:ℝ)-1/2):ℝ):ℂ))
      =O[atTop] (fun T : ℝ => T^(-(n:ℝ)-3/2)) := by
  let J := fun k => weightedPower (weightedOrder (n+1) k) (A k)
  let df := J (n+2)
  have hstep' (k : ℕ) (hk : k≤n+1) (x : ℝ) (hx : 0<x) :
      HasDerivAt (J k) (J (k+1) x) x :=
    weighted_power_ladder hx (hlad k hk x hx) (hstep k hk x hx)
  have hcontJ (k : ℕ) (hk : k≤n+1) : ContinuousOn (A k) (Ioi 0) :=
    fun x hx => (hlad k hk x hx).continuousAt.continuousWithinAt
  have hb (k : ℕ) (hk : k≤n+2) (x : ℝ) (hx : 0<x) : ‖A k x‖≤C := by
    by_cases h1 : x≤1
    · exact hs k hk x ⟨hx,h1⟩
    · have hh := ht k hk x (le_of_not_ge h1)
      refine hh.trans ?_
      have hxpow : x^(-((n:ℝ)+3)) ≤ x^(0:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) (by have hn : (0:ℝ)≤n := Nat.cast_nonneg _; linarith)
      simpa using mul_le_mul_of_nonneg_left hxpow hC
  have hexp (k : ℕ) : weightedOrder (n+1) k - ((n:ℝ)+3) ≤ -2 := by
    have hk : 0≤(k:ℝ) := Nat.cast_nonneg _
    unfold weightedOrder
    push_cast
    linarith
  have qn : weightedOrder (n+1) (n+1) = -1/2 := by unfold weightedOrder; ring
  have qd : weightedOrder (n+1) (n+2) = -3/2 := by unfold weightedOrder; push_cast; ring
  apply localized_watson_model n f coef J df C hC hsub
  · exact fun k hk => hstep' k hk.le
  · intro T hT k hk
    refine weighted_power_integrable hC ?_ (hexp k) (hcontJ k hk)
      (hs k (by omega)) (ht k (by omega))
    have hk' : (k:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast hk
    unfold weightedOrder
    linarith
  · intro T hT k hk
    apply weighted_power_left_boundary _ (fun x hx => hs k (by omega) x ⟨hx.1,hx.2.le⟩)
    have hk' : (k:ℝ)<((n+1:ℕ):ℝ) := by exact_mod_cast hk
    have hk'' : (k:ℝ)≤(n:ℝ) := by exact_mod_cast (show k≤n by omega)
    unfold weightedOrder
    push_cast
    linarith
  · intro T hT k hk
    exact weighted_power_right_boundary hC (hexp k) (ht k (by omega))
  · exact hstep' (n+1) le_rfl
  · intro x hx
    simp only [J,qn,weighted_power_norm hx]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hb (n+1) (by omega) x hx)
      (Real.rpow_nonneg hx.le (-1/2:ℝ))
  · intro x hx
    simp only [df,J,qd,weighted_power_norm hx]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hb (n+2) le_rfl x hx)
      (Real.rpow_nonneg hx.le (-3/2:ℝ))
  · intro T hT a ha
    have hd : ContinuousOn df (Ioi a) := by
      unfold df J weightedPower
      refine ContinuousOn.mul (fun x hx => ?_) (hcont.mono (Ioi_subset_Ioi ha.le))
      exact (Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_rpow_const x _ (Or.inl (ha.trans hx).ne'))).continuousWithinAt
    exact (hd.mul (fun x hx => (phase_hasDerivAt T x).continuousAt.continuousWithinAt)).aestronglyMeasurable measurableSet_Ioi
  · intro T hT a ha
    exact ((hstep' (n+1) le_rfl a ha).continuousAt.mul (phase_hasDerivAt T a).continuousAt).continuousWithinAt
  · intro T hT
    exact weighted_power_right_boundary hC (hexp (n+1)) (ht (n+1) (by omega))

#print axioms smoothed_weighted_ladder_asymptotic
end SAQG.Full.Dynamics.Section30.Watson
