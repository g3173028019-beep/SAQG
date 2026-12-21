import Gravity.MaterialSecondJets

/-! An actual non-quiet azimuth/phase registration example for §9.
The pure phase is not in the kernel of the angular registration covector P
on every moving field. This concerns the two registration rows, not the
other metric rows or a claim that the moving Cauchy history exists. -/

open Matrix
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialMovingPhase
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 850000
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

def phaseCoefficient (κ θ : ℝ) : ℝ := κ*(1-Real.cos θ)
def baseNormSq (κ : ℝ) : ℝ := 3*κ/2
def rotatingLength (κ θ w : ℝ) : ℝ :=
  Real.sqrt (baseNormSq κ+phaseCoefficient κ θ*w^2)

def angularCompactField (κ k y Z z θ χ w : ℝ) (u : ℝ) : M3 :=
  referenceCompact κ k (y+u) Z z θ (χ+w*u)

/-- Actual norm of the matrix derivative along the moving compact azimuth
and phase. The rotated readout is conjugate to the ordinary left current. -/
theorem actual_moving_angular_length (κ k y Z z θ χ w : ℝ) (hκ : 0<κ) :
    Real.sqrt (normSq κ (referenceRotatedLeft κ k y Z z θ χ
      (opVelocity (angularCompactField κ k y Z z θ χ w) 0))) =
      rotatingLength κ θ w := by
  have h := actual_combined_reference_line κ k y Z z θ χ 1 0 0 0 w hκ
  dsimp only at h
  unfold rotatingLength baseNormSq phaseCoefficient angularCompactField
  simp only [one_mul, zero_mul, add_zero, one_pow, mul_one,
    zero_pow (by decide : (2:ℕ)≠0), mul_zero] at h
  exact congrArg Real.sqrt h


private theorem norm_rotated (κ : ℝ) (A B : M3) : normSq κ (A*B)=normSq κ (B*A) := by
  unfold normSq pair
  rw [show (A*B)*(A*B)=A*(B*(A*B)) by simp [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm A (B*(A*B))]
  rw [show (B*(A*B))*A=(B*A)*(B*A) by simp [Matrix.mul_assoc]]

/-- The unrotated \(U^{-1}U_y\) from the exact moving registered matrix
inverse has the very same length: no assumption about commute of the
off-block angular current and the compact block is used. -/
theorem actual_native_angular_length (κ k y Z z θ χ w : ℝ) (hκ : 0<κ) :
    let dU := opVelocity (angularCompactField κ k y Z z θ χ w) 0
    let C := movingCompactInv κ k y 0 Z z θ χ
    Real.sqrt (normSq κ (C*dU))=rotatingLength κ θ w := by
  dsimp only
  have h : movingCompactInv κ k y 0 Z z θ χ*
      opVelocity (angularCompactField κ k y Z z θ χ w) 0 =
      GInv (k*z+χ) θ (k*z-χ)*
        (E (T0 κ) (-Z)*P0Inverse y*opVelocity (angularCompactField κ k y Z z θ χ w) 0) := by
    simp [movingCompactInv,E,Matrix.mul_assoc]
  rw [h,norm_rotated]
  simpa [referenceRotatedLeft,Matrix.mul_assoc] using actual_moving_angular_length κ k y Z z θ χ w hκ

private theorem phaseCoefficient_nonneg (κ θ : ℝ) (hκ : 0≤κ) :
    0≤phaseCoefficient κ θ := mul_nonneg hκ (sub_nonneg.mpr (Real.cos_le_one θ))

theorem rotatingLength_positive (κ θ w : ℝ) (hκ : 0<κ) :
    0<rotatingLength κ θ w := by
  apply Real.sqrt_pos.2
  exact add_pos_of_pos_of_nonneg (by unfold baseNormSq; positivity)
    (mul_nonneg (phaseCoefficient_nonneg κ θ hκ.le) (sq_nonneg w))

theorem rotatingLength_sq (κ θ w : ℝ) (hκ : 0<κ) :
    (rotatingLength κ θ w)^2=baseNormSq κ+phaseCoefficient κ θ*w^2 := by
  apply Real.sq_sqrt
  exact (add_pos_of_pos_of_nonneg (by unfold baseNormSq; positivity)
    (mul_nonneg (phaseCoefficient_nonneg κ θ hκ.le) (sq_nonneg w))).le

theorem rotatingLength_deriv (κ θ w : ℝ) (hκ : 0<κ) :
    HasDerivAt (rotatingLength κ θ)
      (phaseCoefficient κ θ*w/rotatingLength κ θ w) w := by
  have hd : HasDerivAt (fun u : ℝ => baseNormSq κ+phaseCoefficient κ θ*u^2)
      (2*phaseCoefficient κ θ*w) w := by
    have hpoly := (((hasDerivAt_id w).fun_mul (hasDerivAt_id w)).const_mul
      (phaseCoefficient κ θ)).const_add (baseNormSq κ)
    have hrate : phaseCoefficient κ θ*(1*w+w*1) = 2*phaseCoefficient κ θ*w := by ring
    change HasDerivAt (fun u : ℝ => baseNormSq κ+phaseCoefficient κ θ*(u*u))
      (phaseCoefficient κ θ*(1*w+w*1)) w at hpoly
    rw [hrate] at hpoly
    simpa only [pow_two] using hpoly
  have hpos : 0<baseNormSq κ+phaseCoefficient κ θ*w^2 :=
    add_pos_of_pos_of_nonneg (by unfold baseNormSq; positivity)
      (mul_nonneg (phaseCoefficient_nonneg κ θ hκ.le) (sq_nonneg w))
  have H := (Real.hasDerivAt_sqrt hpos.ne').comp w hd
  change HasDerivAt (rotatingLength κ θ)
    (1/(2*rotatingLength κ θ w)*(2*phaseCoefficient κ θ*w)) w at H
  convert H using 1
  field_simp [(rotatingLength_positive κ θ w hκ).ne'] <;> ring

/-- Literal mark of the two angular variables, with radius and optical
parameters constant along the selected ring. The two rate arguments are
independent first jets; the actual compact derivative is checked above. -/
def twoAngularMark (κ θ r B₀ h₀ H χ φy χy : ℝ) : ℝ :=
  r^2*φy/2-B₀^2/2-(h₀+H*Real.sin χ)*rotatingLength κ θ χy

def phaseP (κ θ h₀ H χ w : ℝ) : ℝ :=
  -(h₀+H*Real.sin χ)*(phaseCoefficient κ θ*w/rotatingLength κ θ w)

theorem phaseP_is_true_mark_rate (κ θ r B₀ h₀ H χ φy w : ℝ) (hκ : 0<κ) :
    HasDerivAt (twoAngularMark κ θ r B₀ h₀ H χ φy) (phaseP κ θ h₀ H χ w) w := by
  unfold twoAngularMark phaseP
  exact ((rotatingLength_deriv κ θ w hκ).const_mul (h₀+H*Real.sin χ) |>.const_sub
    (r^2*φy/2-B₀^2/2)).congr_deriv (by ring)

def phaseS (κ θ H χ w : ℝ) : ℝ := -H*Real.cos χ*rotatingLength κ θ w

theorem phaseS_is_true_mark_rate (κ θ r B₀ h₀ H χ φy w : ℝ) :
    HasDerivAt (fun v => twoAngularMark κ θ r B₀ h₀ H v φy w) (phaseS κ θ H χ w) χ := by
  have h := (((Real.hasDerivAt_sin χ).const_mul H).const_add h₀).mul_const
    (rotatingLength κ θ w) |>.const_sub (r^2*φy/2-B₀^2/2)
  change HasDerivAt (fun v => twoAngularMark κ θ r B₀ h₀ H v φy w) _ χ at h
  convert h using 1
  unfold phaseS
  ring

theorem polarP_is_true_mark_rate (κ θ r B₀ h₀ H χ φy w : ℝ) :
    HasDerivAt (fun v => twoAngularMark κ θ r B₀ h₀ H χ v w) (r^2/2) φy := by
  have h := ((((hasDerivAt_id φy).const_mul (r^2)).div_const 2).sub_const (B₀^2/2)).sub_const
    ((h₀+H*Real.sin χ)*rotatingLength κ θ w)
  change HasDerivAt (fun v => twoAngularMark κ θ r B₀ h₀ H χ v w) _ φy at h
  simpa only [mul_one] using h

/-- The Q reading costs the angular derivative of the P reading. On the
constant-rate moving ring the two speed terms combine to its quiet
positive d² in the numerator, but not to a zero P on naked phase. -/
def phaseQ (κ θ H χ w : ℝ) : ℝ :=
  -H*Real.cos χ*baseNormSq κ/rotatingLength κ θ w

theorem phaseQ_is_true_integrated_mark (κ θ h₀ H χ₀ w y : ℝ) (hκ : 0<κ) :
    phaseS κ θ H (χ₀+w*y) w-
      deriv (fun v => phaseP κ θ h₀ H (χ₀+w*v) w) y=
      phaseQ κ θ H (χ₀+w*y) w := by
  have hχ : HasDerivAt (fun v : ℝ => χ₀+w*v) w y := by
    simpa using ((hasDerivAt_id y).const_mul w).const_add χ₀
  have h := (((hχ.sin.const_mul H).const_add h₀).neg.mul_const
    (phaseCoefficient κ θ*w/rotatingLength κ θ w))
  change HasDerivAt (fun v => phaseP κ θ h₀ H (χ₀+w*v) w) _ y at h
  rw [h.deriv]
  unfold phaseS phaseQ
  have hL := rotatingLength_sq κ θ w hκ
  field_simp [(rotatingLength_positive κ θ w hκ).ne']
  linear_combination -H*Real.cos (χ₀+w*y)*hL

theorem naked_phase_not_P_null (κ θ h₀ H w : ℝ) (hκ : 0<κ)
    (hc : Real.cos θ≠1) (hh : h₀≠0) (hw : w≠0) :
    phaseP κ θ h₀ H 0 w≠0 := by
  unfold phaseP phaseCoefficient
  rw [Real.sin_zero,mul_zero,add_zero]
  have hc' : 1-Real.cos θ≠0 := sub_ne_zero.mpr hc.symm
  exact mul_ne_zero (neg_ne_zero.mpr hh) <|
    div_ne_zero (mul_ne_zero (mul_ne_zero hκ.ne' hc') hw)
      (rotatingLength_positive κ θ w hκ).ne'


open SAQG.Sections.Gravity.QuietMaterialReference (S B f) in
theorem source_ring_naked_phase_not_P_null
    (κ θ S0 d x w : ℝ) (hκ : 0<κ)
    (hθ₁ : 0<θ) (hθ₂ : θ<Real.pi) (hS0 : 0<S0) (hS : 0<S S0 x)
    (hrad : 0<S S0 x^2-d^2) (h0rad : 0<S0^2-d^2)
    (hd : d≠0) (hx : x≠0) (hw : w≠0) :
    phaseP κ θ (f S0 d x) (Real.sqrt (2*κ)*Real.sin (θ/2)) 0 w≠0 := by
  apply naked_phase_not_P_null _ _ _ _ _ hκ _ _ hw
  · intro h
    have hlt₁ : -(2*Real.pi)<θ := by linarith [Real.pi_pos]
    have hlt₂ : θ<2*Real.pi := by linarith [Real.pi_pos]
    have hn := (Real.cos_eq_one_iff_of_lt_of_lt hlt₁ hlt₂).mp h
    linarith
  · unfold f
    apply div_ne_zero _ (mul_ne_zero (by norm_num) hd)
    unfold B
    rw [Real.sq_sqrt hrad.le,show S S0 0=S0 by simp [S],Real.sq_sqrt h0rad.le]
    have hs : S S0 x<S0 := by
      unfold S
      apply sub_lt_self
      exact div_pos (sq_pos_of_ne_zero hx) (by positivity)
    have hm := mul_pos (sub_pos.mpr hs) (add_pos hS0 hS)
    nlinarith

abbrev AngularDirection := ℝ × ℝ

def measuredP (κ θ r h₀ H χ w : ℝ) (u : AngularDirection) : ℝ :=
  r^2/2*u.1+phaseP κ θ h₀ H χ w*u.2

def measuredQ (κ θ H χ w : ℝ) (u : AngularDirection) : ℝ :=
  phaseQ κ θ H χ w*u.2


theorem actual_two_directional_P (κ θ r B₀ h₀ H χ φy w : ℝ)
    (u : AngularDirection) (hκ : 0<κ) :
    HasDerivAt (fun e : ℝ => twoAngularMark κ θ r B₀ h₀ H χ
      (φy+e*u.1) (w+e*u.2)) (measuredP κ θ r h₀ H χ w u) 0 := by
  have hu1 : HasDerivAt (fun e : ℝ => φy+e*u.1) u.1 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const u.1).const_add φy
  have hu2 : HasDerivAt (fun e : ℝ => w+e*u.2) u.2 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const u.2).const_add w
  have H₁ := ((hu1.const_mul (r^2)).div_const 2).sub_const (B₀^2/2)
  have H₂ := (rotatingLength_deriv κ θ w hκ).comp_of_eq 0 hu2 (by simp)
  have H' := H₁.fun_sub (H₂.const_mul (h₀+H*Real.sin χ))
  change HasDerivAt (fun e : ℝ => twoAngularMark κ θ r B₀ h₀ H χ
    (φy+e*u.1) (w+e*u.2)) _ 0 at H'
  convert H' using 1
  unfold measuredP phaseP
  ring

theorem actual_two_directional_Q (κ θ r h₀ H χ₀ w y : ℝ) (u : AngularDirection) (hκ : 0<κ) :
    phaseS κ θ H (χ₀+w*y) w*u.2-
      deriv (fun v => measuredP κ θ r h₀ H (χ₀+w*v) w u) y=
      measuredQ κ θ H (χ₀+w*y) w u := by
  have hχ : HasDerivAt (fun v : ℝ => χ₀+w*v) w y := by
    simpa using ((hasDerivAt_id y).const_mul w).const_add χ₀
  have h := (((hχ.sin.const_mul H).const_add h₀).neg.mul_const
    (phaseCoefficient κ θ*w/rotatingLength κ θ w))
  change HasDerivAt (fun v => phaseP κ θ h₀ H (χ₀+w*v) w) _ y at h
  have hP := (h.mul_const u.2).const_add (r^2/2*u.1)
  change HasDerivAt (fun v => measuredP κ θ r h₀ H (χ₀+w*v) w u) _ y at hP
  rw [hP.deriv]
  unfold measuredQ
  rw [←phaseQ_is_true_integrated_mark κ θ h₀ H χ₀ w y hκ,h.deriv]
  ring

def correctedFirst (r : ℝ) : AngularDirection := (2/r^2,0)

def correctedSecond (κ θ r h₀ H χ w : ℝ) : AngularDirection :=
  (-(phaseP κ θ h₀ H χ w)/((r^2/2)*phaseQ κ θ H χ w),1/phaseQ κ θ H χ w)

theorem corrected_polar_phase_pair (κ θ r h₀ H χ w : ℝ)
    (hκ : 0<κ) (hr : r≠0) (hH : H≠0) (hx : Real.cos χ≠0) :
    let E₁ := correctedFirst r
    let E₂ := correctedSecond κ θ r h₀ H χ w
    measuredP κ θ r h₀ H χ w E₁=1 ∧ measuredQ κ θ H χ w E₁=0 ∧
      measuredP κ θ r h₀ H χ w E₂=0 ∧ measuredQ κ θ H χ w E₂=1 := by
  have hQ : phaseQ κ θ H χ w≠0 := by
    have hd : baseNormSq κ≠0 := by unfold baseNormSq; positivity
    unfold phaseQ
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hH) hx) hd)
      (rotatingLength_positive κ θ w hκ).ne'
  dsimp [correctedFirst,correctedSecond,measuredP,measuredQ]
  constructor
  · field_simp [hr,hQ] <;> ring
  constructor
  · ring
  constructor
  · field_simp [hr,hQ] <;> ring
  · field_simp [hr,hQ] <;> ring


theorem corrected_second_analytic_in_phase (κ θ r h₀ H w χ : ℝ)
    (hκ : 0<κ) (hr : r≠0) (hH : H≠0) (hx : Real.cos χ≠0) :
    AnalyticAt ℝ (fun z => correctedSecond κ θ r h₀ H z w) χ := by
  have hp : AnalyticAt ℝ (fun z => phaseP κ θ h₀ H z w) χ := by
    unfold phaseP
    exact (analyticAt_const.add (analyticAt_const.mul Real.analyticAt_sin)).neg.mul analyticAt_const
  have hq : AnalyticAt ℝ (fun z => phaseQ κ θ H z w) χ := by
    unfold phaseQ
    exact (((analyticAt_const.mul Real.analyticAt_cos).mul analyticAt_const).div_const)
  have hn : phaseQ κ θ H χ w≠0 := by
    have hd : baseNormSq κ≠0 := by unfold baseNormSq; positivity
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hH) hx) hd)
      (rotatingLength_positive κ θ w hκ).ne'
  have hn' : (r^2/2)*phaseQ κ θ H χ w≠0 :=
    mul_ne_zero (div_ne_zero (pow_ne_zero 2 hr) (by norm_num)) hn
  have hqd : AnalyticAt ℝ (fun z => (r^2/2)*phaseQ κ θ H z w) χ :=
    analyticAt_const.mul hq
  exact (hp.neg.div hqd hn').prod (analyticAt_const.div hq hn)

#print axioms actual_moving_angular_length
#print axioms actual_native_angular_length
#print axioms phaseP_is_true_mark_rate
#print axioms phaseQ_is_true_integrated_mark
#print axioms naked_phase_not_P_null
#print axioms source_ring_naked_phase_not_P_null
#print axioms actual_two_directional_P
#print axioms actual_two_directional_Q
#print axioms corrected_polar_phase_pair
#print axioms corrected_second_analytic_in_phase

end
end SAQG.Sections.Gravity.MaterialMovingPhase

