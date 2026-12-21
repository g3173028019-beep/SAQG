import Release.Angular

/-! §34 finite normalized Legendre/Jacobi polynomial coefficients in the
literal transfer coordinate t/a. These are the polynomial kernels in
the hypothesized hard dispersion formula, not a proof that the actual
crossed amplitude admits that dispersion formula. -/
namespace SAQG.Release.TransferKernels
open MeasureTheory Set
open SAQG.Release.Crossing SAQG.Release.Angular
noncomputable section
set_option maxHeartbeats 950000

/-- Normalized finite expansion of P_n^(0,β)(1+2u); β=0 is Legendre.
Here the normalized hypergeometric series terminates at n. -/
def jacobiShifted (n β : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), ((n.choose k:ℕ):ℝ)*
    ((Nat.choose (n+β+k) k:ℕ):ℝ)*u^k

private def coef (n β k : ℕ) : ℝ :=
  ((n.choose k:ℕ):ℝ)*((Nat.choose (n+β+k) k:ℕ):ℝ)

theorem jacobiShifted_zero (n β : ℕ) : jacobiShifted n β 0 = 1 := by
  unfold jacobiShifted
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · simp

private theorem mono_zero_deriv (a : ℝ) (k : ℕ) :
    HasDerivAt (fun t : ℝ => (t/a)^k) (if k=1 then a⁻¹ else 0) 0 := by
  have H := ((hasDerivAt_id (0:ℝ)).div_const a).fun_pow k
  by_cases hk : k=1
  · subst k
    simpa [id_eq] using H
  · cases k with
    | zero =>
      simpa only [pow_zero,ite_eq_right (by decide : ¬ (0:ℕ)=1)] using hasDerivAt_const (0:ℝ) (1:ℝ)
    | succ k =>
      have hn : k ≠ 0 := by omega
      rw [ite_eq_right hk]
      simpa only [id_eq,zero_div,Nat.succ_sub_one,zero_pow hn,mul_zero,zero_mul] using H

/-- The derivative at physical transfer t=0, retaining the rescaling. -/
theorem jacobi_transfer_deriv (n β : ℕ) (a : ℝ) :
    HasDerivAt (fun t : ℝ => jacobiShifted n β (t/a))
      (((n:ℝ)*((n:ℝ)+(β:ℝ)+1))/a) 0 := by
  have H :
      HasDerivAt (fun t : ℝ =>
        ∑ k ∈ Finset.range (n+1), coef n β k*(t/a)^k)
        (∑ k ∈ Finset.range (n+1), coef n β k*(if k=1 then a⁻¹ else 0)) 0 := by
    apply HasDerivAt.fun_sum
    exact fun k _ => (mono_zero_deriv a k).const_mul (coef n β k)
  have hSum : (∑ k ∈ Finset.range (n+1), coef n β k*(if k=1 then a⁻¹ else 0)) =
      ((n:ℝ)*((n:ℝ)+(β:ℝ)+1))/a := by
    rw [Finset.sum_eq_single 1]
    · simp [coef,Nat.choose_one_right,div_eq_mul_inv]
    · intro k _ hk
      simp [hk]
    · intro h
      have hn : n=0 := by simp at h; omega
      subst n
      simp [coef]
  rw [hSum] at H
  exact H

def directKernel (j : ℕ) (a t : ℝ) : ℝ :=
  jacobiShifted j 0 (t/a)/(Real.pi*a^4*a)

def crossedKernel (j : ℕ) (a t : ℝ) : ℝ :=
  jacobiShifted (j-4) 8 (t/a)/(Real.pi*a^4*(a+t))

theorem direct_transfer_deriv (j : ℕ) (a : ℝ) (ha : 0 < a) :
    HasDerivAt (directKernel j a) ((j:ℝ)*((j:ℝ)+1)/massDen 6 a) 0 := by
  have H := (jacobi_transfer_deriv j 0 a).div_const (Real.pi*a^4*a)
  convert H using 1
  · rfl
  · unfold massDen
    push_cast
    field_simp [Real.pi_ne_zero,ha.ne']
    ring

/-- For j≥4 the derivative of the crossed denominator contributes
the extra -1. In particular at j=4 this is negative, not zero. -/
theorem crossed_transfer_deriv (j : ℕ) (a : ℝ) (ha : 0 < a) (hj : 4 ≤ j) :
    HasDerivAt (crossedKernel j a) (((j:ℝ)*((j:ℝ)+1)-21)/massDen 6 a) 0 := by
  have hA := jacobi_transfer_deriv (j-4) 8 a
  have hD : HasDerivAt (fun t : ℝ => (Real.pi*a^4)*(a+t)) (Real.pi*a^4) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_add a).const_mul (Real.pi*a^4)
  have hn : (Real.pi*a^4)*(a+0) ≠ 0 := by positivity
  have H := hA.div hD hn
  convert H using 1
  · rfl
  · simp only [massDen,jacobiShifted_zero,zero_div,add_zero,Nat.cast_ofNat]
    rw [Nat.cast_sub hj]
    field_simp [Real.pi_ne_zero,ha.ne']
    ring

/-- Algebraic Wigner-factor cancellation in the nonvanishing crossed
normalization. This does not replace a proof of helicity dispersion. -/
theorem crossed_wigner_factor_cancel (j : ℕ) (a t : ℝ) (ha : a ≠ 0)
    (hat : a+t ≠ 0) :
    ((1+t/a)^4*jacobiShifted (j-4) 8 (t/a))/
      (Real.pi*(a+t)^4*(a+t)) = crossedKernel j a t := by
  unfold crossedKernel
  field_simp [ha,hat,Real.pi_ne_zero]

/-- If the post-subtraction physical amplitude is even and the hard
transfer derivative is actually justified, its signed moment is
exactly minus the separate subtraction/light-cut/contour derivative.
Neither legitimacy of the exchange of limits nor the latter value is
built into the polynomial computation. -/
theorem remainder_from_even_hard_transfer {μ : Measure ℝ}
    (w : ResolvedWeights) (r : ℝ) (full hard residual : ℝ → ℝ) (dres : ℝ)
    (hDec : ∀ t, full t = hard t+residual t) (hEven : ∀ t, full (-t)=full t)
    (hHard : HasDerivAt hard (∫ a in Ici r, signedAngular w a/massDen 6 a ∂μ) 0)
    (hResidual : HasDerivAt residual dres 0) :
    (∫ a in Ici r, signedAngular w a/massDen 6 a ∂μ) = -dres := by
  have hFull : HasDerivAt full ((∫ a in Ici r, signedAngular w a/massDen 6 a ∂μ)+dres) 0 :=
    (hHard.add hResidual).congr_of_eventuallyEq (Filter.Eventually.of_forall hDec)
  linarith [crossing_even_derivative full _ hFull hEven]

#print axioms jacobi_transfer_deriv
#print axioms direct_transfer_deriv
#print axioms crossed_transfer_deriv
#print axioms crossed_wigner_factor_cancel
#print axioms remainder_from_even_hard_transfer
end
end SAQG.Release.TransferKernels
