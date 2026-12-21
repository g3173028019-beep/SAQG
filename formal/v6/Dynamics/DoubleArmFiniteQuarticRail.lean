import Dynamics.DoubleArmHessianCalibration
import Dynamics.DoubleArmGroundBounds

/-! The actual finite Hamiltonian is compared with its quadratic
quiet expansion before taking a low-sector limit. The optional
coherent exchange is exactly the same on both sides. This is a
genuine uniform operator remainder bound on the original magnetic
basis, not an assumption about how the spin rotates or converges. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm

def quadraticQuietSpinHamiltonian (P : GuideSupport) (N : ℕ)
    (ν L X a b d ħ Ω : ℝ) (hd : 0<d) (hg : ∀ k ∈ P.levels, d≤k.mass^2) : RealLoad N :=
  Matrix.diagonal (fun i =>
    ν*spinJ N*L*quietQuadratic P X a b d hd hg*(imbalance i)^2+ħ*Ω*spinJ N) -
    (ħ*Ω) • spinOne N

theorem actual_finite_quiet_quartic_entry (P : GuideSupport) (N : ℕ)
    (ν L X a b d : ℝ) (hN : 0<N) (hν : 0≤ν) (hL : 0≤L)
    (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d) (hg : ∀ k ∈ P.levels,d≤k.mass^2)
    (i : Fin (N+1)) :
    let K := ν*spinJ N*L
    let B := quietQuadratic P X a b d hd hg
    let C := guideWorkJ P X a b*quietFourthEnvelope X d
    0≤quietPotential P N ν L X a b i-K*B*(imbalance i)^2 ∧
      quietPotential P N ν L X a b i-K*B*(imbalance i)^2≤K*C*(imbalance i)^4 := by
  intro K B C
  let z := imbalance i
  let J := guideWorkJ P X a b
  let β := actualQuietFraction P X a b d hd hg
  let W := quietFourthEnvelope X d
  have hZ : |z|≤1 := by
    by_contra! h
    have H := pow_lt_pow_left₀ h (zero_le_one : (0:ℝ)≤1) (by norm_num : (2:ℕ)≠0)
    rw [sq_abs,one_pow] at H
    exact (not_lt_of_ge (imbalance_sq_lt_one hN i).le) H
  have hJ : 0<J := quietGuideJ_positive P X a b d hX ha hb hd hg
  have hK : 0≤K := by
    unfold K
    exact mul_nonneg (mul_nonneg hν (spinJ_pos hN).le) hL
  have hB : B=J*β := actual_quietQuadratic_matched_guide_fraction P X a b d hX ha hb hd hg
  have hRatio : measuredMovingF P 1 X a b z / measuredNormalF P 1 X a b = splitWork P X a b z / J := by
    unfold measuredMovingF measuredNormalF J
    field_simp [Real.pi_ne_zero,hJ.ne'] <;> ring
  have h := actual_quiet_quadratic_calibration P 1 X a b d z zero_lt_one hX ha hb hd hg hZ
  rw [hRatio] at h
  have hEq : quietPotential P N ν L X a b i-K*B*(imbalance i)^2 =
      (K*J)*(splitWork P X a b z/J-1-β*z^2) := by
    rw [hB]
    change K*(splitWork P X a b z-J)-K*(J*β)*z^2=_
    have hD : J*(splitWork P X a b z/J)=splitWork P X a b z := by
      rw [mul_comm,div_mul_cancel₀ _ hJ.ne']
    linear_combination -K*hD
  rw [hEq]
  exact ⟨mul_nonneg (mul_nonneg hK hJ.le) h.1,
    by
      change (K*J)*(splitWork P X a b z/J-1-β*z^2)≤K*(J*W)*z^4
      have H := mul_le_mul_of_nonneg_left h.2.1 (mul_nonneg hK hJ.le)
      change (K*J)*(splitWork P X a b z/J-1-β*z^2)≤(K*J)*(W*z^4) at H
      nlinarith only [H]⟩

theorem actual_finite_quiet_quartic_operator (P : GuideSupport) (N : ℕ)
    (ν L X a b d ħ Ω : ℝ) (hN : 0<N) (hν : 0≤ν) (hL : 0≤L)
    (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d) (hg : ∀ k ∈ P.levels,d≤k.mass^2)
    (v : State N) :
    let H := loadHamiltonian P N ν L X a b ħ Ω
    let HQ := quadraticQuietSpinHamiltonian P N ν L X a b d ħ Ω hd hg
    let U := (ν*spinJ N*L)*(guideWorkJ P X a b*quietFourthEnvelope X d)
    normSq ((H-HQ) *ᵥ v)≤U^2*normSq ((Matrix.diagonal (fun i => (imbalance i)^4)) *ᵥ v) := by
  intro H HQ U
  let A := fun i : Fin (N+1) =>
    quietPotential P N ν L X a b i-(ν*spinJ N*L)*quietQuadratic P X a b d hd hg*(imbalance i)^2
  have hΔ : H-HQ=Matrix.diagonal A := by
    unfold H HQ loadHamiltonian quadraticQuietSpinHamiltonian
    rw [show ∀ x y z : RealLoad N, (x-z)-(y-z)=x-y by intro x y z; abel]
    ext i j
    by_cases e : i=j
    · subst j
      simp [A,Matrix.sub_apply] <;> ring
    · simp [A,Matrix.sub_apply,Matrix.diagonal_apply_ne,e]
  rw [hΔ]
  unfold normSq dotProduct
  simp only [Matrix.mulVec_diagonal,← pow_two,mul_pow]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _=>?_
  have hE := actual_finite_quiet_quartic_entry P N ν L X a b d hN hν hL hX ha hb hd hg i
  have hSq := pow_le_pow_left₀ (show 0≤A i from hE.1) (show A i≤U*(imbalance i)^4 from hE.2) 2
  rw [mul_pow] at hSq
  exact (mul_le_mul_of_nonneg_right hSq (sq_nonneg (v i))).trans_eq (by ring)

#print axioms actual_finite_quiet_quartic_entry
#print axioms actual_finite_quiet_quartic_operator
end SAQG.Full.Dynamics.DoubleArm
