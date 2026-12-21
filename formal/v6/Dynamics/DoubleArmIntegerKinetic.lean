import Dynamics.DoubleArmIntegerCounterprep
import Dynamics.DoubleArmCalibration

/-! The literal weighted kinetic readout of the integer-spin bare
energy minimizer. The unweighted half is not asserted to be exactly
the measured value; the latter samples the two neighboring loads. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1200000

private theorem measured_arm_work_even (P : GuideSupport) (M X a b z : ℝ) :
    measuredMovingF P M X a b (-z)=measuredMovingF P M X a b z := by
  unfold measuredMovingF splitWork
  rw [mul_neg,← sub_eq_add_neg,sub_neg_eq_add]
  exact congrArg (fun t : ℝ=>M*(t/2)/(4*Real.pi)) (add_comm _ _)

private theorem integerSpinJ_eval (j : ℕ) : spinJ (2*j)=(j:ℝ) := by
  unfold spinJ
  push_cast
  ring

theorem actual_integer_center_kinetic_exact (P : GuideSupport) (j : ℕ)
    (M X a b : ℝ) (hj : 0 < j) :
    let A := normalizedSpinOne (2*j)
    let F := physicalArmWorkMatrix P (2*j) M X a b
    let ζ := (spinRadius (2*j))⁻¹
    energy (A*F*A) (integerCenterState j) = measuredMovingF P M X a b ζ / 2 := by
  intro A F ζ
  let m := integerSpinCenter j
  let v := integerCenterState j
  let u := A *ᵥ v
  let p := measuredMovingF P M X a b ζ
  have hA : Aᵀ=A := by simp [A,normalizedSpinOne,spinOne_symmetric]
  have hJ := integerSpinJ_eval j
  have hm : (m.val:ℝ)=(j:ℝ) := rfl
  have hVec : F *ᵥ u = p • u := by
    funext i
    change (Matrix.diagonal (fun i => measuredMovingF P M X a b (imbalance i)) *ᵥ u) i = p*u i
    rw [Matrix.mulVec_diagonal]
    by_cases hL : i.val+1=m.val
    · have h : (i.val:ℝ)+1=(m.val:ℝ) := by exact_mod_cast hL
      have e : imbalance i = -ζ := by
        unfold imbalance magneticLabel ζ
        rw [hJ,show (i.val:ℝ)-(j:ℝ)= -1 by linarith only [h,hm],neg_div,one_div]
      rw [e,measured_arm_work_even]
    · by_cases hR : m.val+1=i.val
      · have h : (m.val:ℝ)+1=(i.val:ℝ) := by exact_mod_cast hR
        have e : imbalance i = ζ := by
          unfold imbalance magneticLabel ζ
          rw [hJ,show (i.val:ℝ)-(j:ℝ)=1 by linarith only [h,hm],one_div]
        rw [e]
      · have e : u i=0 := by
          unfold u v integerCenterState
          rw [Matrix.mulVec_single_one,Matrix.col_apply]
          change (spinRadius (2*j))⁻¹*spinOne (2*j) i m=0
          simp [spinOne,hL,hR]
        rw [e,mul_zero,mul_zero]
  have hn : normSq u=1/2 := by
    have H := actual_integer_bare_center_halves_spin_one_squared j hj
    change energy (A*A) v=1/2 at H
    unfold energy at H
    rw [← Matrix.mulVec_mulVec] at H
    have E := Matrix.dotProduct_transpose_mulVec A v u
    rw [hA] at E
    exact E.symm.trans H
  unfold energy
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  change v⬝ᵥ(A *ᵥ (F *ᵥ u))=p/2
  have E := Matrix.dotProduct_transpose_mulVec A v (p • u)
  rw [hA] at E
  rw [hVec,E,smul_dotProduct,smul_eq_mul]
  change p*normSq u=p/2
  rw [hn]
  ring

theorem actual_integer_center_kinetic_matched_error (P : GuideSupport) (j : ℕ)
    (M X a b d : ℝ) (hj : 0 < j) (hM : 0 < M) (hX : 0 < X)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hg : ∀ k ∈ P.levels,d ≤ k.mass^2) :
    let A := normalizedSpinOne (2*j)
    let F := physicalArmWorkMatrix P (2*j) M X a b
    let F₀ := measuredNormalF P M X a b
    let ζ := (spinRadius (2*j))⁻¹
    let β := actualQuietFraction P X a b d hd hg
    let e := (2*energy (A*F*A) (integerCenterState j))/F₀-1-β*ζ^2
    0 ≤ e ∧ e ≤ quietFourthEnvelope X d*ζ^4 ∧
      F₀/2 < energy (A*F*A) (integerCenterState j) := by
  intro A F F₀ ζ β e
  let r : Fin (2*j+1) := ⟨j+1,by omega⟩
  have hr : imbalance r=ζ := by
    unfold imbalance magneticLabel ζ
    rw [integerSpinJ_eval]
    change (((j+1:ℕ):ℝ)-(j:ℝ))/spinRadius (2*j)=(spinRadius (2*j))⁻¹
    push_cast
    rw [show (j:ℝ)+1-(j:ℝ)=1 by ring,one_div]
  have hζ : 0<ζ := inv_pos.2 (spinRadius_pos (by omega : 0 < 2*j))
  have hz : |ζ| ≤ 1 := by
    have h := imbalance_sq_lt_one (by omega : 0 < 2*j) r
    rw [hr] at h
    by_contra! H
    have E := pow_lt_pow_left₀ H (zero_le_one : (0:ℝ) ≤ 1) (by decide : (2:ℕ)≠0)
    rw [sq_abs,one_pow] at E
    linarith only [h,E]
  have h := actual_quiet_quadratic_calibration P M X a b d ζ hM hX ha hb hd hg hz
  have K := actual_integer_center_kinetic_exact P j M X a b hj
  change energy (A*F*A) (integerCenterState j)=measuredMovingF P M X a b ζ/2 at K
  have hEq : 2*energy (A*F*A) (integerCenterState j)=measuredMovingF P M X a b ζ := by
    rw [K]
    ring
  have hF₀ : 0 < F₀ := by
    have H := actual_base_guide_positive P X a b d hX ha hb hd hg
    unfold F₀ measuredNormalF
    positivity
  have hβ : 0<β := (actual_quiet_fraction_between_zero_and_one P X a b d hX ha hb hd hg).1
  have hE : e=measuredMovingF P M X a b ζ/F₀-1-β*ζ^2 := by unfold e; rw [hEq]
  have he₀ : 0 ≤ e := by rw [hE]; exact h.1
  have he₁ : e ≤ quietFourthEnvelope X d*ζ^4 := by rw [hE]; exact h.2.1
  have hRatio : 1 < measuredMovingF P M X a b ζ/F₀ := by
    have hPos : 0<β*ζ^2 := by positivity
    rw [hE] at he₀
    linarith only [he₀,hPos]
  have hGt := (lt_div_iff₀ hF₀).1 hRatio
  exact ⟨he₀,he₁,by rw [K]; exact div_lt_div_of_pos_right (by simpa using hGt) two_pos⟩

#print axioms actual_integer_center_kinetic_exact
#print axioms actual_integer_center_kinetic_matched_error
end SAQG.Full.Dynamics.DoubleArm
