import Dynamics.DoubleArmSpinCoordinates

/-! The actual finite Schwinger hopping has the exact low-index
square-root scaling used in §22. This identity is on the physical
ladder; using it in the polarized direction-one basis separately
requires the genuine spin rotation, not a fitted oscillator limit. -/
noncomputable section
namespace SAQG.Full.Dynamics.DoubleArm

def rescaledSchwingerHopping (N k : ℕ) : ℝ :=
  hopping N k/Real.sqrt (spinJ N)

def limitingPositionHopping (k : ℕ) : ℝ := Real.sqrt (((k:ℝ)+1)/2)

theorem actual_rescaled_schwinger_hopping (N k : ℕ) (hN : 0<N) (hk : k≤N) :
    rescaledSchwingerHopping N k =
      limitingPositionHopping k*Real.sqrt (1-(k:ℝ)/(N:ℝ)) := by
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hk' : (k:ℝ)≤(N:ℝ) := by exact_mod_cast hk
  have hJ := spinJ_pos hN
  have hz : 0≤1-(k:ℝ)/(N:ℝ) := sub_nonneg.mpr ((div_le_one hN').2 hk')
  have hP : 0≤((k:ℝ)+1)/2 := by positivity
  apply (sq_eq_sq₀ (by unfold rescaledSchwingerHopping hopping; positivity)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  simp only [rescaledSchwingerHopping,limitingPositionHopping,hopping]
  rw [div_pow,div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hP,Real.sq_sqrt hz,
    Real.sq_sqrt hJ.le,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk]
  unfold spinJ
  field_simp [hN'.ne']
  <;> ring

theorem actual_rescaled_schwinger_hopping_error (N k : ℕ) (hN : 0<N) (hk : k≤N) :
    0≤limitingPositionHopping k-rescaledSchwingerHopping N k ∧
      limitingPositionHopping k-rescaledSchwingerHopping N k≤
        limitingPositionHopping k*((k:ℝ)/(N:ℝ)) := by
  rw [actual_rescaled_schwinger_hopping N k hN hk]
  let t := (k:ℝ)/(N:ℝ)
  let a := limitingPositionHopping k
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have ht₀ : 0≤t := by unfold t; positivity
  have ht₁ : t≤1 := (div_le_one hN').2 (by exact_mod_cast hk)
  have ha : 0≤a := Real.sqrt_nonneg _
  have hs₀ : 0≤Real.sqrt (1-t) := Real.sqrt_nonneg _
  have hs₂ : (Real.sqrt (1-t))^2=1-t := Real.sq_sqrt (sub_nonneg.2 ht₁)
  have hs₁ : Real.sqrt (1-t)≤1 := by
    apply (sq_le_sq₀ hs₀ zero_le_one).1
    rw [hs₂,one_pow]
    linarith
  have hsL : 1-t≤Real.sqrt (1-t) := by
    calc
      _ = (Real.sqrt (1-t))^2 := hs₂.symm
      _ ≤ _ := by simpa only [pow_two] using mul_le_of_le_one_right hs₀ hs₁
  change 0≤a-a*Real.sqrt (1-t) ∧ a-a*Real.sqrt (1-t)≤a*t
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hs₁ ha]
  · linarith only [mul_le_mul_of_nonneg_left hsL ha]

#print axioms actual_rescaled_schwinger_hopping
#print axioms actual_rescaled_schwinger_hopping_error
end SAQG.Full.Dynamics.DoubleArm
