import Dynamics.DoubleArmOscillator

/-! Explicit coefficient equations for the even ground and first odd
candidate of the same quadratic band operator. This concerns the
limiting oscillator, not convergence of the finite eigenvalues. -/
noncomputable section
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1000000

def oscillatorEta (α B : ℝ) : ℝ :=
  (oscillatorGap α B-α)/(oscillatorGap α B+α)

theorem oscillatorEta_calibration (α B : ℝ) (hα : 0 < α) (hB : 0 < B) :
    let η := oscillatorEta α B
    let ω := oscillatorGap α B
    0 < η ∧ η < 1 ∧ B*(1-η)=ω-α ∧
      (B/2)*(η⁻¹-η)=ω ∧ (B/2)*(η⁻¹+η)=α+B := by
  intro η ω
  have HW := oscillator_gap_and_excess α B hα hB
  have hw : ω^2=α*(α+2*B) := HW.1
  have hp : α < ω := HW.2.1
  have hplus : 0 < ω+α := by linarith
  have hminus : 0 < ω-α := by linarith
  have heta : η=(ω-α)/(ω+α) := rfl
  have h₀ : 0 < η := by rw [heta]; exact div_pos hminus hplus
  have h₁ : η < 1 := by rw [heta,div_lt_one hplus]; linarith
  have hOffset : B*(1-η)=ω-α := by
    rw [heta]
    field_simp [hplus.ne']
    nlinarith only [hw]
  have hGap : (B/2)*(η⁻¹-η)=ω := by
    rw [heta,inv_div]
    field_simp [hplus.ne',hminus.ne']
    nlinarith only [congrArg (fun r : ℝ => ω*r) hw]
  refine ⟨h₀,h₁,hOffset,hGap,?_⟩
  nlinarith only [hOffset,hGap]

def oscillatorParityStep (σ : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt ((2*(k:ℝ)+2*σ+1)/(2*(k:ℝ)+2))

def oscillatorParityWeight (σ : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt ((2*(k:ℝ)+σ+1)*(2*(k:ℝ)+σ+2))

def squeezedParityVector (η σ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => -(η*oscillatorParityStep σ k)*squeezedParityVector η σ k

def applyQuadraticParityBand (α B σ : ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((α+B)*(2*(k:ℝ)+σ)+B/2)*v k+
    (B/2)*(oscillatorParityWeight σ k*v (k+1)+
      (if k=0 then 0 else oscillatorParityWeight σ (k-1)*v (k-1)))

private theorem oscillatorParityWeight_eq_step (σ : ℝ) (k : ℕ) (hσ : σ=0 ∨ σ=1) :
    oscillatorParityWeight σ k = (2*(k:ℝ)+2)*oscillatorParityStep σ k := by
  have hσ₀ : 0 ≤ σ := by rcases hσ with h|h <;> rw [h] <;> norm_num
  have hK : 0 < 2*(k:ℝ)+2 := by positivity
  unfold oscillatorParityWeight oscillatorParityStep
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hK.le (Real.sqrt_nonneg _))).mp
  rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  rcases hσ with h|h
  · rw [h]; field_simp [hK.ne']; ring
  · rw [h]; field_simp [hK.ne']; ring

private theorem oscillator_parity_upper (η σ : ℝ) (k : ℕ) (hσ : σ=0 ∨ σ=1) :
    oscillatorParityWeight σ k*squeezedParityVector η σ (k+1) =
      -(η*(2*(k:ℝ)+2*σ+1))*squeezedParityVector η σ k := by
  have hs : 0 ≤ σ := by rcases hσ with h|h <;> rw [h] <;> norm_num
  have hK : 0 < 2*(k:ℝ)+2 := by positivity
  simp only [squeezedParityVector,oscillatorParityWeight_eq_step σ k hσ]
  have e : (oscillatorParityStep σ k)^2=(2*(k:ℝ)+2*σ+1)/(2*(k:ℝ)+2) :=
    Real.sq_sqrt (by positivity)
  have E : (2*(k:ℝ)+2)*(oscillatorParityStep σ k)^2=2*(k:ℝ)+2*σ+1 := by
    rw [e,mul_comm,div_mul_cancel₀ _ hK.ne']
  linear_combination -(η*squeezedParityVector η σ k)*E

private theorem oscillator_parity_lower (η σ : ℝ) (k : ℕ) (hη : η≠0) (hσ : σ=0 ∨ σ=1) :
    (if k=0 then 0 else oscillatorParityWeight σ (k-1)*squeezedParityVector η σ (k-1)) =
      -((2*(k:ℝ))*η⁻¹)*squeezedParityVector η σ k := by
  cases k with
  | zero => simp
  | succ k =>
      simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one,Nat.cast_succ,
        oscillatorParityWeight_eq_step σ k hσ,squeezedParityVector]
      field_simp [hη]
      <;> ring

/-- Both the even and odd explicit coefficients solve their exact
limiting band eigen-equations. The finite-spin approximation and the
completion of the spectral variational argument are separate. -/
theorem squeezed_explicit_parity_eigen_equation (α B σ : ℝ) (k : ℕ)
    (hα : 0 < α) (hB : 0 < B) (hσ : σ=0 ∨ σ=1) :
    let η := oscillatorEta α B
    let V := squeezedParityVector η σ
    applyQuadraticParityBand α B σ V k =
      (oscillatorExcess α B+σ*oscillatorGap α B)*V k := by
  intro η V
  have ⟨hη,_,hOff,hGap,hMid⟩ := oscillatorEta_calibration α B hα hB
  unfold applyQuadraticParityBand V
  rw [oscillator_parity_upper η σ k hσ,oscillator_parity_lower η σ k hη.ne' hσ]
  unfold oscillatorExcess
  have C : ((α+B)*(2*(k:ℝ)+σ)+B/2)+(B/2)*
      (-(η*(2*(k:ℝ)+2*σ+1))-((2*(k:ℝ))*η⁻¹)) =
        (oscillatorGap α B-α)/2+σ*oscillatorGap α B := by
    change B*(1-η)=oscillatorGap α B-α at hOff
    change (B/2)*(η⁻¹-η)=oscillatorGap α B at hGap
    change (B/2)*(η⁻¹+η)=α+B at hMid
    linear_combination (1/2:ℝ)*hOff+σ*hGap-(2*(k:ℝ)+σ)*hMid
  linear_combination (squeezedParityVector η σ k)*C

#print axioms oscillatorEta_calibration
#print axioms squeezed_explicit_parity_eigen_equation
end SAQG.Full.Dynamics.DoubleArm
