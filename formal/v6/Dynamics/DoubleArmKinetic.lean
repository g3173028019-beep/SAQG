import Dynamics.DoubleArmCasimir
import Dynamics.DoubleArmContraction
import Dynamics.DoubleArmSharedKernel

/-! Actual ordered coherent exchange on the real finite spin space.
The guide weight is diagonal in the physical magnetic coordinate,
where the single-swap scalar envelope applies. The reversal needed
for the noncommuting sandwich follows from transpose contraction. -/
noncomputable section
open Matrix MeasureTheory Set Filter
open SAQG.Full.Dynamics
namespace SAQG.Full.Dynamics.DoubleArm

theorem actual_base_guide_positive (P : GuideSupport) (X a b d : ℝ)
    (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ i ∈ P.levels, d ≤ i.mass^2) : 0<guideWorkJ P X a b := by
  let μ := doubleGuideMeasure P a b d hd hg
  let _ : IsFiniteMeasure μ := doubleGuideMeasure_finite P a b d hd hg
  let f := fun y : ℝ => (X+y)⁻¹
  have hAE := doubleGuideMeasure_gap P a b d hd hg
  have hf : Measurable f := by unfold f; fun_prop
  have hp : ∀ᵐ y ∂μ, 0<f y :=
    hAE.mono (fun y hy => inv_pos.2 (by linarith))
  have hI : Integrable f μ := by
    refine (integrable_const d⁻¹).mono' hf.aestronglyMeasurable ?_
    filter_upwards [hAE] with y hy
    have h : d≤X+y := by linarith
    unfold f
    rw [Real.norm_of_nonneg (inv_nonneg.2 (hd.le.trans h))]
    exact inv_anti₀ hd h
  have hs : Function.support f =ᵐ[μ] univ :=
    hp.mono (fun _ h=>by simp [Function.mem_support,h.ne'])
  have hPos := (integral_pos_iff_support_of_nonneg_ae (hp.mono (fun _ h=>h.le)) hI).2
    (by rw [measure_congr hs]; exact Measure.measure_univ_pos.2 (doubleGuideMeasure_ne_zero P a b d hd hg ha hb))
  rw [← measured_split_guide_transform P X a b d hd hg hX.le ha.le hb.le] at hPos
  exact pos_of_mul_pos_right hPos (by positivity)

def normalizedArmWork (P : GuideSupport) (N : ℕ) (X a b : ℝ) (i : Fin (N+1)) : ℝ :=
  splitWork P X a b (imbalance i)/guideWorkJ P X a b

def physicalArmWorkMatrix (P : GuideSupport) (N : ℕ) (M X a b : ℝ) : RealLoad N :=
  diagonal (fun i => measuredMovingF P M X a b (imbalance i))

theorem actual_measured_arm_weight (P : GuideSupport) (N : ℕ) (X a b d : ℝ)
    (hN : 0<N) (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ i ∈ P.levels, d ≤ i.mass^2) (i : Fin (N+1)) :
    0≤normalizedArmWork P N X a b i ∧
      normalizedArmWork P N X a b i*(1-(imbalance i)^2)≤1 := by
  have hz : |imbalance i|≤1 := by
    have h := imbalance_sq_lt_one hN i
    by_contra! hn
    have hh := pow_lt_pow_left₀ hn (zero_le_one : (0:ℝ)≤1) (by norm_num : (2:ℕ)≠0)
    rw [sq_abs,one_pow] at hh
    linarith
  have hJ := actual_base_guide_positive P X a b d hX ha hb hd hg
  have H := actual_split_guide_and_reserve P X a b d (imbalance i) hX ha hb hd hg hz
  have hM : 0≤splitWork P X a b (imbalance i) := by
    have hs : 0≤quietQuadratic P X a b d hd hg*(imbalance i)^2 :=
      mul_nonneg H.1.le (sq_nonneg _)
    linarith [H.2.1]
  have hs : (1-(imbalance i)^2)*splitWork P X a b (imbalance i)≤guideWorkJ P X a b :=
    sub_nonneg.mp H.2.2.2.1
  unfold normalizedArmWork
  refine ⟨div_nonneg hM hJ.le,?_⟩
  rw [div_mul_eq_mul_div,div_le_one hJ,mul_comm]
  exact hs

theorem actual_ordered_guide_operator_reserve (P : GuideSupport) (N : ℕ)
    (M X a b d : ℝ) (hN : 0<N) (hM : 0<M) (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ i ∈ P.levels, d ≤ i.mass^2) (v : State N) :
    let X₁ := normalizedSpinOne N
    let F := physicalArmWorkMatrix P N M X a b
    let F₀ := measuredNormalF P M X a b
    0≤energy (X₁*F*X₁) v ∧ energy (X₁*F*X₁) v≤F₀*normSq v := by
  intro X₁ F F₀
  let B := normalizedArmWork P N X a b
  let R := fun i => Real.sqrt (B i)
  let D : RealLoad N := diagonal R
  let Z := normalizedSpinThree N
  have hB (i : Fin (N+1)) := actual_measured_arm_weight P N X a b d hN hX ha hb hd hg i
  have hR (i : Fin (N+1)) : (R i)^2=B i := Real.sq_sqrt (hB i).1
  have hXsym : X₁ᵀ=X₁ := by simp [X₁,normalizedSpinOne,spinOne_symmetric]
  have hDsym : Dᵀ=D := by simp [D]
  have hC (w : State N) : normSq ((X₁*D) *ᵥ w)≤normSq w := by
    have H : normSq ((X₁*D) *ᵥ w)+normSq (Z *ᵥ (D *ᵥ w))≤normSq (D *ᵥ w) := by
      rw [← Matrix.mulVec_mulVec]
      exact actual_normalized_casimir_bound N hN (D *ᵥ w)
    have hdiff : normSq (D *ᵥ w)-normSq (Z *ᵥ (D *ᵥ w)) =
        ∑ i,B i*(1-(imbalance i)^2)*(w i)^2 := by
      unfold Z normalizedSpinThree D normSq dotProduct
      simp only [Matrix.mulVec_diagonal,← pow_two,mul_pow]
      simp_rw [hR,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hU : (∑ i,B i*(1-(imbalance i)^2)*(w i)^2)≤normSq w := by
      unfold normSq dotProduct
      apply Finset.sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_right (hB i).2 (sq_nonneg (w i))
      simpa only [one_mul,pow_two] using h
    apply le_trans _ hU
    rw [← hdiff]
    exact (le_sub_iff_add_le).2 H
  have hF₀ : 0<F₀ := by
    have h := actual_base_guide_positive P X a b d hX ha hb hd hg
    unfold F₀ measuredNormalF
    positivity
  have hF : F=F₀ • (D*D) := by
    have hJ := actual_base_guide_positive P X a b d hX ha hb hd hg
    unfold F physicalArmWorkMatrix D
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases he : i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul]
      rw [← pow_two,hR]
      unfold F₀ B normalizedArmWork measuredNormalF measuredMovingF
      field_simp [hJ.ne',Real.pi_ne_zero]
    · simp [Matrix.diagonal_apply_ne,he]
  have hOrd := ordered_sandwich_from_contraction X₁ D hXsym hDsym hC v
  have hEn : energy (X₁*F*X₁) v = F₀*quadraticEnergy (X₁*(D*D)*X₁) v := by
    rw [hF,Matrix.mul_smul,Matrix.smul_mul]
    unfold energy quadraticEnergy
    rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  rw [hEn]
  exact ⟨mul_nonneg hF₀.le hOrd.1,mul_le_mul_of_nonneg_left hOrd.2 hF₀.le⟩

#print axioms actual_ordered_guide_operator_reserve
end SAQG.Full.Dynamics.DoubleArm
