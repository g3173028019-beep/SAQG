import Dynamics.DoubleArmTilt
import Dynamics.ComplianceCone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Literal two derivatives of the actual quiet measured guide at fixed
station settings; composition with the conserved split. No inference
about a nonuniform orientation equation or moving support trajectory. -/
noncomputable section
open MeasureTheory Set Filter Topology
open SAQG.Full.Dynamics.ComplianceCone
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1600000

def quietGuideMoment (P : GuideSupport) (X a b d : ℝ) (hd : 0<d)
    (hg : ∀ k ∈ P.levels, d≤k.mass^2) (n : ℕ) : ℝ :=
  moment (doubleGuideMeasure P a b d hd hg) id X n / (8*Real.pi)

theorem actual_guideWork_hasDeriv (P : GuideSupport) (X a b d : ℝ)
    (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d) (hg : ∀ k ∈ P.levels, d≤k.mass^2) :
    HasDerivAt (fun x => guideWorkJ P x a b) (-quietGuideMoment P X a b d hd hg 2) X := by
  let μ := doubleGuideMeasure P a b d hd hg
  let _ : IsFiniteMeasure μ := doubleGuideMeasure_finite P a b d hd hg
  have hG : ∀ᵐ y ∂μ, 0 ≤ id y := (doubleGuideMeasure_gap P a b d hd hg).mono
    (fun y hy => hd.le.trans hy)
  have H := (moment_hasDeriv μ id measurable_id hG X hX 0).div_const (8*Real.pi)
  have he : (fun x => guideWorkJ P x a b)=ᶠ[𝓝 X] (fun x => moment μ id x 1/(8*Real.pi)) := by
    filter_upwards [Ioi_mem_nhds hX] with x hx
    have hJ := measured_split_guide_transform P x a b d hd hg (show 0<x from hx).le ha.le hb.le
    apply (eq_div_iff (show 8*Real.pi≠0 by positivity)).2
    simpa only [mul_comm,μ,moment,id_eq,pow_one] using hJ
  have H' := H.congr_of_eventuallyEq he
  simpa only [quietGuideMoment,μ,Nat.zero_add,Nat.cast_one,neg_one_mul,neg_div] using H'

theorem actual_guideWork_secondDeriv (P : GuideSupport) (X a b d : ℝ)
    (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d) (hg : ∀ k ∈ P.levels, d≤k.mass^2) :
    HasDerivAt (fun x => deriv (fun t => guideWorkJ P t a b) x)
      (2*quietGuideMoment P X a b d hd hg 3) X := by
  let μ := doubleGuideMeasure P a b d hd hg
  let _ : IsFiniteMeasure μ := doubleGuideMeasure_finite P a b d hd hg
  have hG : ∀ᵐ y ∂μ, 0 ≤ id y := (doubleGuideMeasure_gap P a b d hd hg).mono
    (fun y hy => hd.le.trans hy)
  have H := ((moment_hasDeriv μ id measurable_id hG X hX 1).div_const (8*Real.pi)).neg
  have he : (fun x => deriv (fun t => guideWorkJ P t a b) x)=ᶠ[𝓝 X]
      (fun x => -(moment μ id x 2/(8*Real.pi))) := by
    filter_upwards [Ioi_mem_nhds hX] with x hx
    exact (actual_guideWork_hasDeriv P x a b d hx ha hb hd hg).deriv
  have H' := H.congr_of_eventuallyEq he
  convert H' using 1
  unfold quietGuideMoment μ
  push_cast
  ring

private theorem leftArm_hasDeriv (X z : ℝ) :
    HasDerivAt (fun w => X+X*w) X z := by
  simpa only [id_eq,mul_one] using ((hasDerivAt_id z).const_mul X).const_add X

private theorem rightArm_hasDeriv (X z : ℝ) :
    HasDerivAt (fun w => X-X*w) (-X) z := by
  simpa only [id_eq,mul_one] using ((hasDerivAt_id z).const_mul X).const_sub X

private theorem original_split_comp_hasDeriv (J : ℝ→ℝ) (X z qp qm : ℝ)
    (hp : HasDerivAt J qp (X+X*z)) (hm : HasDerivAt J qm (X-X*z)) :
    HasDerivAt (fun w => (J (X+X*w)+J (X-X*w))/2) (X*(qp-qm)/2) z := by
  have H₁ := hp.comp z (leftArm_hasDeriv X z)
  have H₂ := hm.comp z (rightArm_hasDeriv X z)
  have H := (H₁.add H₂).div_const 2
  convert H using 1
  · funext w
    rfl
  · ring

theorem actual_quiet_split_hessian (P : GuideSupport) (X a b d : ℝ)
    (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d) (hg : ∀ k ∈ P.levels, d≤k.mass^2) :
    HasDerivAt (fun z => deriv (splitWork P X a b) z)
      (X^2*deriv (fun x => deriv (fun t => guideWorkJ P t a b) x) X) 0 := by
  let J := fun x => guideWorkJ P x a b
  let D := fun z => X*(deriv J (X+X*z)-deriv J (X-X*z))/2
  let q := 2*quietGuideMoment P X a b d hd hg 3
  have base : HasDerivAt (deriv J) q X := actual_guideWork_secondDeriv P X a b d hX ha hb hd hg
  have atp : HasDerivAt (deriv J) q (X+X*0) := by simpa only [mul_zero,add_zero] using base
  have atm : HasDerivAt (deriv J) q (X-X*0) := by simpa only [mul_zero,sub_zero] using base
  have hd₁ := atp.comp 0 (leftArm_hasDeriv X 0)
  have hd₂ := atm.comp 0 (rightArm_hasDeriv X 0)
  have hd₃ := ((hd₁.sub hd₂).const_mul X).div_const 2
  have hdD : HasDerivAt D (X^2*q) 0 := by
    convert hd₃ using 1
    · funext z
      rfl
    · ring
  have he : (fun z => deriv (splitWork P X a b) z)=ᶠ[𝓝 (0:ℝ)] D := by
    have hu : Ioo (-1:ℝ) 1 ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hu] with z hz
    have hp : 0<X+X*z := by
      rw [show X+X*z=X*(1+z) by ring]
      exact mul_pos hX (by have := hz.1; linarith)
    have hm : 0<X-X*z := by
      rw [show X-X*z=X*(1-z) by ring]
      exact mul_pos hX (by have := hz.2; linarith)
    have h₁ := actual_guideWork_hasDeriv P (X+X*z) a b d hp ha hb hd hg
    have h₂ := actual_guideWork_hasDeriv P (X-X*z) a b d hm ha hb hd hg
    change deriv (fun t => (J (X+X*t)+J (X-X*t))/2) z = _
    rw [(original_split_comp_hasDeriv J X z _ _ h₁ h₂).deriv]
    unfold D
    rw [h₁.deriv,h₂.deriv]
  rw [base.deriv]
  exact hdD.congr_of_eventuallyEq he

/-- The stated positive time-reversal-even phase-lock potential has
zero first derivative and an exact positive angular curvature at equal division. -/
theorem physical_phase_lock_balance_hessian (κ : ℝ) (hκ : 0<κ) :
    let V := fun θ : ℝ => κ*(1-Real.sin (2*θ))
    HasDerivAt V 0 (Real.pi/4) ∧ HasDerivAt (deriv V) (4*κ) (Real.pi/4) := by
  intro V
  have hV (θ : ℝ) : HasDerivAt V (-2*κ*Real.cos (2*θ)) θ := by
    have ha : HasDerivAt (fun t : ℝ => 2*t) 2 θ := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id θ).const_mul 2
    have h := (((Real.hasDerivAt_sin (2*θ)).comp θ ha).const_sub 1).const_mul κ
    convert h using 1
    · funext t
      rfl
    · ring
  have hK : 2*(Real.pi/4)=Real.pi/2 := by ring
  constructor
  · simpa only [hK,Real.cos_pi_div_two,mul_zero] using hV (Real.pi/4)
  · have ha : HasDerivAt (fun t : ℝ => 2*t) 2 (Real.pi/4) := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id (Real.pi/4)).const_mul 2
    have H := ((Real.hasDerivAt_cos (2*(Real.pi/4))).comp (Real.pi/4) ha).const_mul (-2*κ)
    have he : deriv V=(fun θ => -2*κ*Real.cos (2*θ)) := funext fun θ => (hV θ).deriv
    rw [he]
    convert H using 1
    · funext t
      rfl
    · rw [hK,Real.sin_pi_div_two]
      ring

private theorem actual_split_first_near_zero (P : GuideSupport) (X a b d z : ℝ)
    (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d) (hg : ∀ k ∈ P.levels, d≤k.mass^2)
    (hz : z ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (splitWork P X a b) (deriv (splitWork P X a b) z) z := by
  have hp : 0<X+X*z := by
    rw [show X+X*z=X*(1+z) by ring]
    exact mul_pos hX (by have := hz.1; linarith)
  have hm : 0<X-X*z := by
    rw [show X-X*z=X*(1-z) by ring]
    exact mul_pos hX (by have := hz.2; linarith)
  let J := fun x => guideWorkJ P x a b
  have h₁ := actual_guideWork_hasDeriv P (X+X*z) a b d hp ha hb hd hg
  have h₂ := actual_guideWork_hasDeriv P (X-X*z) a b d hm ha hb hd hg
  have H := original_split_comp_hasDeriv J X z _ _ h₁ h₂
  change HasDerivAt (splitWork P X a b) _ z at H
  rw [H.deriv]
  exact H

/-- The derivative of the actual reserve is taken after the ordered
normal charge is held fixed. No derivatives of F₀ were removed. -/
theorem actual_matched_reserve_second_derivative (P : GuideSupport) (M X a b d : ℝ)
    (hM : 0<M) (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d) (hg : ∀ k ∈ P.levels, d≤k.mass^2) :
    let J := guideWorkJ P X a b
    let F₀ := measuredNormalF P M X a b
    deriv (fun z => deriv (splitWork P X a b) z) 0/(2*J) +
      deriv (fun z => deriv (sharedLocalReserve P M X a b) z) 0/(2*F₀)=1 := by
  intro J F₀
  let S := splitWork P X a b
  let c := M/(4*Real.pi)
  let P₀ := fun z => c*S z
  let G := fun z : ℝ => 1-z^2
  let R := sharedLocalReserve P M X a b
  let S₂ := deriv (fun z => deriv S z) 0
  have eR (z : ℝ) : R z=F₀-G z*P₀ z := by
    unfold R F₀ G P₀ S c sharedLocalReserve measuredNormalF measuredMovingF
    ring
  have e0 : P₀ 0=F₀ := by
    unfold P₀ S F₀ c measuredNormalF splitWork
    simp only [mul_zero,add_zero,sub_zero]
    ring
  have hG (z : ℝ) : HasDerivAt G (-2*z) z := by
    have H := ((hasDerivAt_id z).pow 2).const_sub 1
    convert H using 1 <;> norm_num <;> ring
  have hA (z : ℝ) (hz : z∈Ioo (-1:ℝ) 1) : HasDerivAt P₀ (c*deriv S z) z :=
    (actual_split_first_near_zero P X a b d z hX ha hb hd hg hz).const_mul c
  have hZ : (0:ℝ)∈Ioo (-1:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have hN : Ioo (-1:ℝ) 1∈𝓝 (0:ℝ) := Ioo_mem_nhds hZ.1 hZ.2
  have hS := actual_quiet_split_hessian P X a b d hX ha hb hd hg
  have hSS : HasDerivAt (fun z => deriv S z) S₂ 0 := by
    unfold S₂ S
    rw [hS.deriv]
    exact hS
  have hRD (z : ℝ) (hz : z∈Ioo (-1:ℝ) 1) :
      deriv R z= -((-2*z)*P₀ z+G z*(c*deriv S z)) := by
    have H := ((hG z).mul (hA z hz)).const_sub F₀
    have H' : HasDerivAt R (-((-2*z)*P₀ z+G z*(c*deriv S z))) z := by
      have e : R=(fun t=>F₀-G t*P₀ t) := funext eR
      rw [e]
      convert H using 1 <;> ring
    exact H'.deriv
  have hlin : HasDerivAt (fun z : ℝ => (-2)*z) (-2) 0 := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul (-2)
  have H := (((hlin.mul (hA 0 hZ)).add ((hG 0).mul (hSS.const_mul c))).neg)
  have H' : HasDerivAt (fun z => deriv R z) (2*F₀-c*S₂) 0 := by
    have he : (fun z => deriv R z)=ᶠ[𝓝 (0:ℝ)] (fun z => -((-2*z)*P₀ z+G z*(c*deriv S z))) :=
      Filter.Eventually.mono hN hRD
    have H' := H.congr_of_eventuallyEq he
    convert H' using 1
    rw [e0]
    norm_num [G]
    ring
  change S₂/(2*J)+deriv (fun z => deriv R z) 0/(2*F₀)=1
  rw [H'.deriv]
  have hJ := quietGuideJ_positive P X a b d hX ha hb hd hg
  unfold F₀ J c measuredNormalF
  field_simp [hM.ne',hJ.ne',Real.pi_ne_zero]
  <;> ring

#print axioms actual_quiet_split_hessian
#print axioms physical_phase_lock_balance_hessian
#print axioms actual_matched_reserve_second_derivative
end SAQG.Full.Dynamics.DoubleArm
