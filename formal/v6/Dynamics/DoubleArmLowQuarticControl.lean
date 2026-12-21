import Dynamics.DoubleArmLowLadder
import Dynamics.DoubleArmFiniteQuarticRail

/-! Exact finite spin control of the real quartic remainder on every
fixed, normalized polarized number vector. No limiting-operator
domain or spectral convergence is assumed here. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1600000

private theorem normSq_neg_local (u : State N) : normSq (-u) = normSq u := by
  unfold normSq
  rw [neg_dotProduct,dotProduct_neg,neg_neg]

private theorem normSq_add_two (u v : State N) :
    normSq (u+v) ≤ 2*(normSq u+normSq v) := by
  unfold normSq dotProduct
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change (u i+v i)*(u i+v i) ≤ 2*(u i*u i+v i*v i)
  nlinarith only [sq_nonneg (u i-v i)]

private theorem rescaled_hopping_sq_on_band (N k m : ℕ)
    (hN : 0 < N) (hk : k ≤ m) (hm : m < N) :
    rescaledSchwingerHopping N k ^ 2 ≤ (((m:ℝ)+1)/2) := by
  have hu := (actual_rescaled_schwinger_hopping_error N k hN (by omega)).1
  have hpos : 0 ≤ rescaledSchwingerHopping N k := by
    unfold rescaledSchwingerHopping hopping
    positivity
  calc
    _ ≤ limitingPositionHopping k ^ 2 := pow_le_pow_left₀ hpos (sub_nonneg.mp hu) 2
    _ = ((k:ℝ)+1)/2 := Real.sq_sqrt (by positivity)
    _ ≤ _ := by have : (k:ℝ) ≤ (m:ℝ) := by exact_mod_cast hk
                linarith

theorem actual_rescaled_transverse_power_on_low_basis (N m p : ℕ)
    (i : Fin (N+1)) (hm : m < N) (hi : i.val+p ≤ m) :
    normSq (((rescaledPhysicalSpinThree N)^p) *ᵥ rotatedUnitState N i) ≤ 
      (2*((m:ℝ)+1))^p := by
  let T := rescaledPhysicalSpinThree N
  let B : ℝ := ((m:ℝ)+1)/2
  have hB : 0 ≤ B := by unfold B; positivity
  have hBase : 2*((m:ℝ)+1) = 4*B := by unfold B; ring
  rw [hBase]
  have hN : 0 < N := by omega
  change normSq ((T^p) *ᵥ rotatedUnitState N i) ≤ (4*B)^p
  induction p generalizing i with
  | zero =>
      simp only [pow_zero,Matrix.one_mulVec]
      rw [rotatedUnitState_unit_low N i (by omega)]
  | succ p IH =>
      rw [pow_succ,← Matrix.mulVec_mulVec]
      have hP : 0 ≤ (4*B)^p := by positivity
      have hStep (k : Fin (N+1)) (hk : k.val+p ≤ m) (a : ℕ) (ha : a ≤ m) :
          normSq ((rescaledSchwingerHopping N a) • ((T^p) *ᵥ rotatedUnitState N k)) ≤ 
            B*(4*B)^p := by
        rw [normSq_scale]
        exact mul_le_mul (rescaled_hopping_sq_on_band N a m hN ha hm) (IH k hk)
          (normSq_nonneg _) hB
      by_cases hi₀ : i.val=0
      · have e : i=(0:Fin (N+1)) := Fin.ext (by simpa using hi₀)
        let r : Fin (N+1) := ⟨1,by omega⟩
        have H := actual_low_rotated_ladder_vacuum N hN
        change T *ᵥ rotatedUnitState N 0 = -((rescaledSchwingerHopping N 0) • rotatedUnitState N r) at H
        rw [e,H,Matrix.mulVec_neg,Matrix.mulVec_smul,normSq_neg_local,pow_succ]
        exact (hStep r (by change 1+p ≤ m; omega) 0 (Nat.zero_le _)).trans (by nlinarith only [mul_nonneg hB hP])
      · let l : Fin (N+1) := ⟨i.val-1,by omega⟩
        let r : Fin (N+1) := ⟨i.val+1,by omega⟩
        have H := actual_low_rotated_ladder N i (Nat.pos_of_ne_zero hi₀) (by omega)
        change T *ᵥ rotatedUnitState N i =
          -((rescaledSchwingerHopping N l.val) • rotatedUnitState N l+
             (rescaledSchwingerHopping N i.val) • rotatedUnitState N r) at H
        rw [H,Matrix.mulVec_neg,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,normSq_neg_local,pow_succ]
        have hL := hStep l (by change i.val-1+p ≤ m; omega) l.val (by change i.val-1 ≤ m; omega)
        have hR := hStep r (by change i.val+1+p ≤ m; omega) i.val (by omega)
        exact (normSq_add_two _ _).trans (by nlinarith only [hL,hR])

private theorem imbalance_fourth_matches_transverse (N : ℕ) (hN : 0 < N) :
    (Matrix.diagonal (fun i : Fin (N+1) => (imbalance i)^4)) =
      ((Real.sqrt (spinJ N+1))⁻¹)^4 • ((rescaledPhysicalSpinThree N)^4) := by
  let j := spinJ N
  have hj : 0 < j := spinJ_pos hN
  have hj' : 0 < j+1 := by positivity
  have hT : rescaledPhysicalSpinThree N =
      Matrix.diagonal (fun i : Fin (N+1) => (Real.sqrt j)⁻¹ * magneticLabel i) := by
    classical
    ext i k
    by_cases h : i=k
    · subst k
      simp [rescaledPhysicalSpinThree,spinThree,j]
    · simp [rescaledPhysicalSpinThree,spinThree,Matrix.diagonal_apply_ne,h]
  rw [hT,Matrix.diagonal_pow]
  classical
  ext i k
  by_cases h : i=k
  · subst k
    simp only [Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul,Pi.pow_apply]
    have e : spinRadius N = Real.sqrt j * Real.sqrt (j+1) :=
      Real.sqrt_mul hj.le (j+1)
    change (magneticLabel i/spinRadius N)^4 =
      ((Real.sqrt (j+1))⁻¹)^4*((Real.sqrt j)⁻¹*magneticLabel i)^4
    rw [e]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hj),ne_of_gt (Real.sqrt_pos.2 hj')]
    <;> ring
  · simp [Matrix.diagonal_apply_ne,h]

/-- The full same-source guide remainder on a fixed physical number vector
tends to zero in norm. This is an explicit uniform inequality with the
rest-work coefficient from the manuscript, not a surrogate polynomial. -/
theorem actual_low_number_quartic_norm_bound (P : GuideSupport) (N m : ℕ)
    (ν L X a b d ħ Ω : ℝ) (hν : 0 ≤ ν) (hL : 0 ≤ L) (hX : 0 < X)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hg : ∀ k ∈ P.levels,d ≤ k.mass^2)
    (i : Fin (N+1)) (hm : m < N) (hi : i.val+4 ≤ m) :
    let H := loadHamiltonian P N ν L X a b ħ Ω
    let HQ := quadraticQuietSpinHamiltonian P N ν L X a b d ħ Ω hd hg
    let C := ν*L*(guideWorkJ P X a b*quietFourthEnvelope X d)
    normSq ((H-HQ) *ᵥ rotatedUnitState N i) ≤ 
      (C/(spinJ N+1))^2 * (2*((m:ℝ)+1))^4 := by
  intro H HQ C
  let j := spinJ N
  have hN : 0 < N := by omega
  have hj : 0 < j := spinJ_pos hN
  have hj' : 0 < j+1 := by positivity
  let U := (ν*j*L)*(guideWorkJ P X a b*quietFourthEnvelope X d)
  have h := actual_finite_quiet_quartic_operator P N ν L X a b d ħ Ω hN hν hL hX ha hb hd hg (rotatedUnitState N i)
  change normSq ((H-HQ) *ᵥ rotatedUnitState N i) ≤ 
    U^2 * normSq ((Matrix.diagonal (fun i => (imbalance i)^4)) *ᵥ rotatedUnitState N i) at h
  rw [imbalance_fourth_matches_transverse N hN,Matrix.smul_mulVec,normSq_scale] at h
  have hpow : ((((Real.sqrt (spinJ N+1))⁻¹)^4)^2) = ((j+1)^4)⁻¹ := by
    change ((((Real.sqrt (j+1))⁻¹)^4)^2) = ((j+1)^4)⁻¹
    rw [← pow_mul,inv_pow,show (4:ℕ)*2=2*4 by decide,pow_mul,Real.sq_sqrt hj'.le]
  rw [hpow,← mul_assoc] at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (actual_rescaled_transverse_power_on_low_basis N m 4 i hm hi) (by positivity)).trans ?_)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hU : U=C*j := by unfold U C; ring
  rw [hU]
  have ht : (C*j)^2*((j+1)^4)⁻¹ = (C/(j+1))^2*(j/(j+1))^2 := by
    field_simp [hj'.ne']
    <;> ring
  rw [ht]
  apply mul_le_of_le_one_right (sq_nonneg _)
  have hh : j/(j+1) ≤ 1 := (div_le_one hj').2 (by linarith)
  exact (pow_le_pow_left₀ (div_nonneg hj.le hj'.le) hh 2).trans_eq (one_pow _)

#print axioms actual_rescaled_transverse_power_on_low_basis
#print axioms actual_low_number_quartic_norm_bound
end SAQG.Full.Dynamics.DoubleArm
