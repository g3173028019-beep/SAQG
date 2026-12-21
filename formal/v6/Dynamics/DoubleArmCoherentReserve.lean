import Dynamics.DoubleArmCoherent
import Dynamics.DoubleArmCalibration
import Dynamics.DoubleArmKinetic

/-! Original coherent-state tension and exchange reserve of §22.
Both use the actual Fp diagonal from the same measured guide.
The displayed fourth-order remainder is bounded before summing over
the true finite coherent preparation. -/
noncomputable section
open Matrix MeasureTheory
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1600000

def coherentGuideTension (P : GuideSupport) (N : ℕ) (X a b : ℝ) : ℝ :=
  ∑ i, (coherentState N i)^2*(splitWork P X a b (imbalance i)/guideWorkJ P X a b)

theorem coherentDirectionOne_exact_eigenvalue (N : ℕ) (hN : 0<N) :
    normalizedSpinOne N *ᵥ coherentState N=
      Real.sqrt (spinJ N/(spinJ N+1)) • coherentState N := by
  have hj := spinJ_pos hN
  have hr := spinRadius_pos hN
  have hRs : spinRadius N^2=spinJ N*(spinJ N+1) := Real.sq_sqrt (by positivity)
  have hEll : (spinRadius N)⁻¹*spinJ N=Real.sqrt (spinJ N/(spinJ N+1)) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    have hs : 0≤spinJ N/(spinJ N+1) := by positivity
    rw [mul_pow,inv_pow,hRs,Real.sq_sqrt hs]
    field_simp [hj.ne',show spinJ N+1≠0 by positivity]
  unfold normalizedSpinOne
  rw [Matrix.smul_mulVec,coherentState_spinOne,smul_smul,hEll]

private theorem coherent_relative_ordered_weight (P : GuideSupport) (N : ℕ) (M X a b d : ℝ)
    (hN : 0<N) (hM : 0<M) (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ k ∈ P.levels, d≤k.mass^2) :
    let U := normalizedSpinOne N
    let F := physicalArmWorkMatrix P N M X a b
    let ψ := coherentState N
    energy (U*F*U) ψ / measuredNormalF P M X a b =
      (spinJ N/(spinJ N+1))*coherentGuideTension P N X a b := by
  intro U F ψ
  let ell := Real.sqrt (spinJ N/(spinJ N+1))
  have hU : Uᵀ=U := by simp [U,normalizedSpinOne,spinOne_symmetric]
  have hEll : U *ᵥ ψ = ell • ψ := coherentDirectionOne_exact_eigenvalue N hN
  have hEllSq : ell^2=spinJ N/(spinJ N+1) := Real.sq_sqrt (by
    have := spinJ_pos hN
    positivity)
  have hOrder : energy (U*F*U) ψ=energy F (U *ᵥ ψ) := by
    unfold energy
    rw [← Matrix.mulVec_mulVec ψ (U*F) U,← Matrix.mulVec_mulVec (U *ᵥ ψ) U F]
    calc
      _ = (F *ᵥ (U *ᵥ ψ))⬝ᵥ(U *ᵥ ψ) := by
        simpa only [hU] using Matrix.dotProduct_transpose_mulVec U ψ (F *ᵥ (U *ᵥ ψ))
      _ = _ := dotProduct_comm _ _
  have hH : energy F (ell • ψ)=ell^2*energy F ψ := by
    unfold energy
    rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    ring
  have hJ := quietGuideJ_positive P X a b d hX ha hb hd hg
  have hGuide : energy F ψ / measuredNormalF P M X a b = coherentGuideTension P N X a b := by
    unfold energy F physicalArmWorkMatrix coherentGuideTension dotProduct
    simp only [Matrix.mulVec_diagonal,ψ]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold measuredNormalF measuredMovingF
    field_simp [hM.ne',hJ.ne',Real.pi_ne_zero]
    <;> ring
  rw [hOrder,hEll,hH,hEllSq,mul_div_assoc,hGuide]

theorem actual_coherent_tension_and_reserve_errors (P : GuideSupport) (N : ℕ) (M X a b d : ℝ)
    (hN : 0<N) (hM : 0<M) (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ k ∈ P.levels, d≤k.mass^2) :
    let j := spinJ N
    let β := actualQuietFraction P X a b d hd hg
    let C := quietFourthEnvelope X d
    let T := coherentGuideTension P N X a b
    let U := normalizedSpinOne N
    let F := physicalArmWorkMatrix P N M X a b
    let R := 1-energy (U*F*U) (coherentState N)/measuredNormalF P M X a b
    0≤T-(1+β/(2*(j+1))) ∧ T-(1+β/(2*(j+1)))≤3*C/(4*(j+1)^2) ∧
      |R-(1-β/2)/(j+1)|≤(1/2+3*C/4)/(j+1)^2 := by
  intro j β C T U F R
  let ψ := coherentState N
  let w := fun i : Fin (N+1) => (ψ i)^2
  let p := fun i : Fin (N+1) => splitWork P X a b (imbalance i)/guideWorkJ P X a b
  let e := fun i : Fin (N+1) => p i-1-β*(imbalance i)^2
  let ε := ∑ i,w i*e i
  have hj : 0<j := spinJ_pos hN
  have hβ : 0<β ∧ β<1 := actual_quiet_fraction_between_zero_and_one P X a b d hX ha hb hd hg
  have hJ := quietGuideJ_positive P X a b d hX ha hb hd hg
  have hC : 0≤C := by
    unfold C quietFourthEnvelope
    have hp := guideRadius_sq_mul_lt_one X d 1 hX hd (by norm_num)
    simp only [one_pow,mul_one] at hp
    exact inv_nonneg.2 (sub_nonneg.mpr hp.le)
  have hnorm : (∑ i,w i)=1 := by
    simpa only [w,ψ,normSq,dotProduct,pow_two] using coherentState_norm N
  have hcal (i : Fin (N+1)) : 0≤e i ∧ e i≤C*(imbalance i)^4 := by
    have hz : |imbalance i|≤1 := by
      by_contra! hn
      have H := pow_lt_pow_left₀ hn (zero_le_one : (0:ℝ)≤1) (by norm_num : (2:ℕ)≠0)
      rw [sq_abs,one_pow] at H
      exact (not_lt_of_ge (imbalance_sq_lt_one hN i).le) H
    have heq : measuredMovingF P M X a b (imbalance i)/measuredNormalF P M X a b=p i := by
      unfold p measuredMovingF measuredNormalF
      field_simp [hM.ne',hJ.ne',Real.pi_ne_zero] <;> ring
    have H := actual_quiet_quadratic_calibration P M X a b d (imbalance i) hM hX ha hb hd hg hz
    change 0≤(measuredMovingF P M X a b (imbalance i)/measuredNormalF P M X a b)-1-β*(imbalance i)^2 ∧
      (measuredMovingF P M X a b (imbalance i)/measuredNormalF P M X a b)-1-β*(imbalance i)^2≤
        C*(imbalance i)^4 ∧ _ at H
    rw [heq] at H
    exact ⟨H.1,H.2.1⟩
  have hε₀ : 0≤ε := Finset.sum_nonneg (fun i _=>mul_nonneg (sq_nonneg (ψ i)) (hcal i).1)
  have hεU : ε≤3*C/(4*(j+1)^2) := by
    have H : ε≤∑ i,w i*(C*(imbalance i)^4) :=
      Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hcal i).2 (sq_nonneg _)
    have hsum : (∑ i,w i*(C*(imbalance i)^4))=C*imbalanceMoment ψ 4 := by
      unfold imbalanceMoment
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold w
      ring
    rw [hsum] at H
    have K := H.trans (mul_le_mul_of_nonneg_left (coherentState_imbalance_two_four N hN).2 hC)
    convert K using 1 <;> ring
  have hT : T=1+β/(2*(j+1))+ε := by
    have hpoint (i : Fin (N+1)) : p i=1+β*(imbalance i)^2+e i := by unfold e; ring
    have H : T=(∑ i,w i)+β*imbalanceMoment ψ 2+ε := by
      unfold T coherentGuideTension imbalanceMoment ε
      change (∑ i,w i*p i)=_
      simp_rw [hpoint,mul_add,mul_one,Finset.sum_add_distrib]
      congr 1
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold w
      ring
    rw [H,hnorm,(coherentState_imbalance_two_four N hN).1]
    change 1+β*(1/(2*(j+1)))+ε=_
    ring
  have hRP : R=1-(j/(j+1))*T := by
    unfold R
    rw [coherent_relative_ordered_weight P N M X a b d hN hM hX ha hb hd hg]
  have hR : R-(1-β/2)/(j+1)=β/(2*(j+1)^2)-(j/(j+1))*ε := by
    rw [hRP,hT]
    field_simp [show j+1≠0 by positivity]
    <;> ring
  have hscale : 0≤j/(j+1) ∧ j/(j+1)≤1 :=
    ⟨by positivity,(div_le_one (by positivity)).2 (by linarith)⟩
  have hV₀ : 0≤(j/(j+1))*ε := mul_nonneg hscale.1 hε₀
  have hVU : (j/(j+1))*ε≤3*C/(4*(j+1)^2) :=
    (mul_le_of_le_one_left hε₀ hscale.2).trans hεU
  have hβL : 0≤β/(2*(j+1)^2) := div_nonneg hβ.1.le (by positivity)
  have hβU : β/(2*(j+1)^2)≤1/(2*(j+1)^2) :=
    div_le_div_of_nonneg_right hβ.2.le (by positivity)
  have he : (1/2+3*C/4)/(j+1)^2 =
      1/(2*(j+1)^2)+3*C/(4*(j+1)^2) := by
    field_simp [show j+1≠0 by positivity] <;> ring
  have hU : 0≤1/(2*(j+1)^2) := by positivity
  have hC' : 0≤3*C/(4*(j+1)^2) := by positivity
  refine ⟨by rw [hT]; linarith,by rw [hT]; linarith,?_⟩
  rw [hR,he,abs_le]
  constructor <;> linarith

#print axioms coherentDirectionOne_exact_eigenvalue
#print axioms actual_coherent_tension_and_reserve_errors
end SAQG.Full.Dynamics.DoubleArm
