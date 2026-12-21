import Dynamics.ShearMixedChannels
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! §15.5: actual finite complex matrix resolvent integrand differentiated
in every matrix direction, including noncommuting directions. This gives
the precise entrywise kernel and its operator-norm majorant at the true
eigenbasis. It does not by itself exchange the improper integral or
differentiate the full matrix logarithm. -/
namespace SAQG.Full.Dynamics
open Matrix ContinuousLinearMap
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 675000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def shearLoadedDiagonal (lam : ι→ℝ) : Matrix ι ι ℂ :=
  diagonal (fun i=>(lam i:ℂ))

def shearDiagonalResolvent (lam : ι→ℝ) (t : ℝ) : Matrix ι ι ℂ :=
  diagonal (fun i=>((lam i+t:ℝ):ℂ)⁻¹)

private def shearDiagResolventUnit (lam : ι→ℝ) (t : ℝ) (H : ∀ i,0<lam i+t) :
    (Matrix ι ι ℂ)ˣ where
  val := diagonal (fun i=>((lam i+t:ℝ):ℂ))
  inv := shearDiagonalResolvent lam t
  val_inv := by
    rw [shearDiagonalResolvent,diagonal_mul_diagonal]
    ext i j
    by_cases E : i=j
    · subst j
      have Z : ((lam i+t:ℝ):ℂ)≠0 := by exact_mod_cast (H i).ne'
      simpa only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Complex.ofReal_add] using mul_inv_cancel₀ Z
    · simp [E]
  inv_val := by
    rw [shearDiagonalResolvent,diagonal_mul_diagonal]
    ext i j
    by_cases E : i=j
    · subst j
      have Z : ((lam i+t:ℝ):ℂ)≠0 := by exact_mod_cast (H i).ne'
      simpa only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Complex.ofReal_add] using inv_mul_cancel₀ Z
    · simp [E]

def shearLogResolventIntegrand (t : ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((1+t:ℝ)⁻¹:ℂ)•1-Ring.inverse (A+(t:ℂ)•1)

theorem shear_log_resolvent_actual_frechet (lam : ι→ℝ) (t : ℝ) (H : ∀ i,0<lam i+t) :
    let D := shearDiagonalResolvent lam t
    HasFDerivAt (shearLogResolventIntegrand t) (mulLeftRight ℂ _ D D)
      (shearLoadedDiagonal lam) := by
  let U := shearDiagResolventUnit lam t H
  let x := shearLoadedDiagonal lam
  let D := shearDiagonalResolvent lam t
  let K : Matrix ι ι ℂ := (t:ℂ)•1
  have Q : (U:Matrix ι ι ℂ)=x+K := by
    unfold U x K shearDiagResolventUnit shearLoadedDiagonal
    ext i j
    by_cases E : i=j
    · subst j; simp
    · simp [E]
  have B : HasFDerivAt Ring.inverse (-mulLeftRight ℂ _ D D) (x+K) := Q ▸ hasFDerivAt_ringInverse U
  let c : Matrix ι ι ℂ := ((1+t:ℝ)⁻¹:ℂ)•1
  have Hd : HasFDerivAt (fun y : Matrix ι ι ℂ=>y+K)
      (ContinuousLinearMap.id ℂ (Matrix ι ι ℂ)) x :=
    (hasFDerivAt_id x).add_const K
  have A : HasFDerivAt (fun y : Matrix ι ι ℂ=>Ring.inverse (y+K))
      (-mulLeftRight ℂ _ D D) x := by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using B.comp x Hd
  have C : HasFDerivAt (fun _ : Matrix ι ι ℂ=>c)
      (0 : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) x :=
    hasFDerivAt_const c x
  change HasFDerivAt (fun y : Matrix ι ι ℂ=>c-Ring.inverse (y+K)) (mulLeftRight ℂ _ D D) x
  convert C.sub A using 1
  rw [zero_sub,neg_neg]

theorem shear_log_resolvent_actual_entry (lam : ι→ℝ) (t : ℝ) (B : Matrix ι ι ℂ) (i j : ι) :
    let D := shearDiagonalResolvent lam t
    (mulLeftRight ℂ _ D D B) i j=B i j/(((lam i+t:ℝ):ℂ)*((lam j+t:ℝ):ℂ)) := by
  dsimp only
  rw [mulLeftRight_apply,shearDiagonalResolvent,Matrix.mul_diagonal,Matrix.diagonal_mul,
    div_eq_mul_inv,_root_.mul_inv_rev]
  ring

theorem shear_actual_resolvent_norm_bound (lam : ι→ℝ) (t δ : ℝ)
    (D : 0<δ) (T : 0≤t) (H : ∀ i,δ≤lam i) :
    ‖shearDiagonalResolvent lam t‖≤(δ+t)⁻¹ := by
  have P : 0<δ+t := add_pos_of_pos_of_nonneg D T
  unfold shearDiagonalResolvent
  rw [Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (inv_nonneg.2 P.le)]
  intro i
  have L : δ+t≤lam i+t := by linarith [H i]
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (P.trans_le L)]
  exact inv_anti₀ P L

private theorem near_resolvent_inverse_norm {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    (u : Rˣ) (E : R) (O : ‖(1:R)‖≤1) (H : ‖(↑u⁻¹:R)‖*‖E‖<1/2) :
    IsUnit ((u:R)+E) ∧ ‖Ring.inverse ((u:R)+E)‖≤2*‖(↑u⁻¹:R)‖ := by
  let T := -((↑u⁻¹:R)*E)
  have T0 : ‖T‖<1/2 := by unfold T; rw [norm_neg]; exact (norm_mul_le _ _).trans_lt H
  have T1 : ‖T‖<1 := T0.trans (by norm_num)
  let V := Units.oneSub T T1
  have Q : (↑(u*V):R)=(u:R)+E := by
    rw [Units.val_mul]
    have VV : (V:R)=1-T := Units.val_oneSub T T1
    rw [VV]
    unfold T
    rw [sub_neg_eq_add,mul_add,mul_one,←mul_assoc,Units.mul_inv,one_mul]
  have NR : ‖(↑V⁻¹:R)‖≤2 := by
    change ‖(↑(Units.oneSub T T1)⁻¹:R)‖≤2
    rw [←NormedRing.inverse_one_sub T T1]
    rw [←geom_series_eq_inverse T T1]
    have K : (1/2:ℝ)≤1-‖T‖ := by linarith
    have K' := (inv_anti₀ (by norm_num : (0:ℝ)<1/2) K).trans_eq (by norm_num : (1/2:ℝ)⁻¹=2)
    exact (tsum_geometric_le_of_norm_lt_one T T1).trans (by linarith)
  refine ⟨⟨u*V,Q⟩,?_⟩
  rw [←Q,Ring.inverse_unit,_root_.mul_inv_rev,Units.val_mul]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right NR (norm_nonneg _))

/-- The single strict gap margin gives one actual common open matrix
perturbation ball for every resolvent under the log integral. -/
theorem shear_uniform_resolvent_gap_ball (lam : ι→ℝ) (δ t : ℝ) (D : 0<δ) (T : 0≤t)
    (H : ∀ i,δ≤lam i) (B : Matrix ι ι ℂ) (U : ‖B-shearLoadedDiagonal lam‖<δ/2) :
    IsUnit (B+(t:ℂ)•1) ∧ ‖Ring.inverse (B+(t:ℂ)•1)‖≤2/(δ+t) := by
  let u := shearDiagResolventUnit lam t (fun i => (add_pos_of_pos_of_nonneg D T).trans_le
    (by linarith [H i]))
  have R : (u : Matrix ι ι ℂ)=shearLoadedDiagonal lam+(t:ℂ)•1 := by
    unfold u shearDiagResolventUnit shearLoadedDiagonal
    ext i j
    by_cases E : i=j
    · subst j; simp
    · simp [E]
  have Q : (u:Matrix ι ι ℂ)+(B-shearLoadedDiagonal lam)=B+(t:ℂ)•1 := by rw [R]; abel
  have N : ‖(↑u⁻¹:Matrix ι ι ℂ)‖≤(δ+t)⁻¹ := shear_actual_resolvent_norm_bound lam t δ D T H
  have P : 0<δ+t := add_pos_of_pos_of_nonneg D T
  have J : ‖(↑u⁻¹:Matrix ι ι ℂ)‖*‖B-shearLoadedDiagonal lam‖<1/2 := by
    have E := (mul_le_mul_of_nonneg_right N (norm_nonneg (B-shearLoadedDiagonal lam))).trans_lt
      (mul_lt_mul_of_pos_left U (inv_pos.2 P))
    exact E.trans_le (by rw [mul_comm,←div_eq_mul_inv]; exact (div_le_iff₀ P).2 (by linarith))
  have O : ‖(1:Matrix ι ι ℂ)‖≤1 := by
    rw [←Matrix.diagonal_one,Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i=>by simp)
  have K := near_resolvent_inverse_norm u (B-shearLoadedDiagonal lam) O J
  rw [Q] at K
  refine ⟨K.1,K.2.trans ?_⟩
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left N (by norm_num)

theorem shear_log_resolvent_diagonal_read (lam : ι→ℝ) (t : ℝ)
    (H : ∀ i,0<lam i+t) :
    Ring.inverse (shearLoadedDiagonal lam+(t:ℂ)•1) = shearDiagonalResolvent lam t := by
  let U := shearDiagResolventUnit lam t H
  have E : (U:Matrix ι ι ℂ) = shearLoadedDiagonal lam+(t:ℂ)•1 := by
    unfold U shearDiagResolventUnit shearLoadedDiagonal
    ext i j
    by_cases H : i=j
    · subst j; simp
    · simp [H]
  rw [←E,Ring.inverse_unit]
  rfl

#print axioms shear_uniform_resolvent_gap_ball
#print axioms shear_log_resolvent_actual_frechet
#print axioms shear_log_resolvent_actual_entry
#print axioms shear_actual_resolvent_norm_bound
end
end SAQG.Full.Dynamics
