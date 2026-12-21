import Dynamics.RingS2Series
import Dynamics.RingS2Variance

/-! Strict log curvature of the physical single-mass pressure winding
sum, not merely log-concavity of its two-variable integrand. Both
derivatives pass through the rapidity integral with a common integrable
Gaussian, then the compact-exhaustion weighted variance bound applies. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace SAQG.Full.Dynamics.RingS2
set_option maxHeartbeats 1200000

def z (v y : ℝ) : ℝ := v+Real.log (Real.cosh y)
def T (y : ℝ) : ℝ := Real.sinh y/Real.cosh y
def V (v y : ℝ) : ℝ := L (z v y)
def A1 (v y : ℝ) : ℝ := L1 (z v y)
def A2 (v y : ℝ) : ℝ := L2 (z v y)
def Vy (v y : ℝ) : ℝ := A1 v y*T y
def Vyy (v y : ℝ) : ℝ := A2 v y*T y^2 + A1 v y/(Real.cosh y)^2
def Vvy (v y : ℝ) : ℝ := A2 v y*T y
def W (v y : ℝ) : ℝ := Real.exp (-V v y)
def Z (v : ℝ) : ℝ := ∫ y, W v y
def E (v : ℝ) : ℝ := ∫ y, A1 v y*W v y
def Q (v : ℝ) : ℝ := ∫ y, (A1 v y^2-A2 v y)*W v y

private theorem W_H (v y : ℝ) : W v y = H (Real.exp v * Real.cosh y) := by
  unfold W V z
  rw [L_exp_neg, Real.exp_add, Real.exp_log (Real.cosh_pos _)]

private theorem A_bound (c x : ℝ) (hc : 0 < c) (hcx : c ≤ x) :
    A x ≤ 6/(1-Real.exp (-2*c)) := by
  have hx := hc.trans_le hcx
  have hp : 0 < Real.sinh x := Real.sinh_pos_iff.2 hx
  have hc1 : 0 < Real.cosh x := Real.cosh_pos _
  have hq : Real.exp (-2*x) ≤ Real.exp (-2*c) := Real.exp_le_exp.2 (by linarith)
  have hd : 0 < 1-Real.exp (-2*c) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hd' : 0 < 1-Real.exp (-2*x) := lt_of_lt_of_le hd (by linarith)
  have he : Real.cosh x/Real.sinh x = (1+Real.exp (-2*x))/(1-Real.exp (-2*x)) := by
    have h : Real.exp x*Real.exp (-2*x) = Real.exp (-x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [Real.cosh_eq,Real.sinh_eq,← h]
    have hp : Real.exp x ≠ 0 := (Real.exp_pos _).ne'
    rw [show Real.exp x-Real.exp x*Real.exp (-2*x) = Real.exp x*(1-Real.exp (-2*x)) by ring]
    field_simp [hp,hd'.ne']
    <;> ring
  unfold A
  rw [he]
  have H' : (1+Real.exp (-2*x))/(1-Real.exp (-2*x)) ≤ 2/(1-Real.exp (-2*c)) := by
    calc
      _ ≤ 2/(1-Real.exp (-2*x)) := by
        apply div_le_div_of_nonneg_right _ hd'.le
        linarith [Real.exp_lt_one_iff.2 (show -2*x < 0 by linarith)]
      _ ≤ 2/(1-Real.exp (-2*c)) := div_le_div_of_nonneg_left (by norm_num) hd (by linarith)
  rw [show (6:ℝ)/(1-Real.exp (-2*c)) = 3*(2/(1-Real.exp (-2*c))) by ring]
  linarith [div_nonneg hp.le hc1.le]

private theorem L2_le_L1 (v : ℝ) : L2 v ≤ L1 v := by
  have hs0 : 0 < s v := by unfold s; positivity
  have hs := Real.sinh_pos_iff.2 hs0
  have hc := Real.cosh_pos (s v)
  have he : L2 v = L1 v-(s v)^2*(3+4*Real.sinh (s v)^2)/
      (Real.sinh (s v)*Real.cosh (s v))^2 := by
    have hA : A (s v) = (3+2*Real.sinh (s v)^2)/(Real.sinh (s v)*Real.cosh (s v)) := by
      unfold A
      field_simp [hs.ne',hc.ne']
      nlinarith [Real.cosh_sq_sub_sinh_sq (s v)]
    unfold L2 B L1
    rw [hA]
    field_simp [hs.ne',hc.ne']
    <;> ring
  rw [he]
  exact sub_le_self _ (by positivity)

private theorem z_y_hasDeriv (v y : ℝ) : HasDerivAt (z v) (T y) y := by
  exact ((Real.hasDerivAt_cosh y).log (Real.cosh_pos _).ne').const_add v

private theorem T_hasDeriv (y : ℝ) : HasDerivAt T (1/(Real.cosh y)^2) y := by
  have H' := (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) (Real.cosh_pos _).ne'
  convert H' using 1 <;> first | rfl | rw [← pow_two,← pow_two,Real.cosh_sq_sub_sinh_sq]

private theorem V_y_hasDeriv (v y : ℝ) : HasDerivAt (V v) (Vy v y) y :=
  (L_hasDeriv (z v y)).comp y (z_y_hasDeriv v y)

private theorem Vy_y_hasDeriv (v y : ℝ) : HasDerivAt (Vy v) (Vyy v y) y := by
  have H' := ((L1_hasDeriv (z v y)).comp y (z_y_hasDeriv v y)).mul (T_hasDeriv y)
  convert H' using 1 <;> first | rfl | (simp only [Vyy,A1,A2,Function.comp_apply]; ring)

private theorem A1_y_hasDeriv (v y : ℝ) : HasDerivAt (A1 v) (Vvy v y) y :=
  (L1_hasDeriv (z v y)).comp y (z_y_hasDeriv v y)

private theorem A1_v_hasDeriv (v y : ℝ) : HasDerivAt (fun i => A1 i y) (A2 v y) v := by
  have H' := (L1_hasDeriv (z v y)).comp v ((hasDerivAt_id v).add_const (Real.log (Real.cosh y)))
  simpa only [A1,A2,z,Function.comp_def,id_eq,mul_one] using H'

private theorem W_v_hasDeriv (v y : ℝ) : HasDerivAt (fun i => W i y) (-A1 v y*W v y) v := by
  have H' := (((L_hasDeriv (z v y)).comp v
    ((hasDerivAt_id v).add_const (Real.log (Real.cosh y)))).neg).exp
  simpa only [W,V,z,A1,Function.comp_def,id_eq,mul_one,one_mul,Pi.neg_apply,mul_comm] using H'

private theorem A1W_hasDeriv (v y : ℝ) :
    HasDerivAt (fun i => A1 i y*W i y) (-((A1 v y)^2-A2 v y)*W v y) v := by
  convert (A1_v_hasDeriv v y).mul (W_v_hasDeriv v y) using 1
  ring

private theorem cont_y (v : ℝ) : Continuous (W v) ∧ Continuous (A1 v) ∧ Continuous (A2 v) ∧
    Continuous (Vyy v) ∧ Continuous (Vvy v) := by
  have hL : Continuous L := continuous_iff_continuousAt.2 (fun v => (L_hasDeriv v).continuousAt)
  have hL1 : Continuous L1 := continuous_iff_continuousAt.2 (fun v => (L1_hasDeriv v).continuousAt)
  have hp : ∀ y, 0 < Real.sinh (s y) := fun y => Real.sinh_pos_iff.2 (by unfold s; positivity)
  have hs : Continuous s := Real.continuous_exp.div_const 2
  have hb : Continuous B :=
    ((Real.continuous_sinh.mul Real.continuous_cosh).mul
      (((Real.continuous_sinh.pow 2).const_mul 2).const_add 3)).sub
      (continuous_id.mul (((Real.continuous_sinh.pow 2).const_mul 4).const_add 3))
  have hL2 : Continuous L2 :=
    (hs.mul (hb.comp hs)).div
      (((Real.continuous_sinh.comp hs).mul (Real.continuous_cosh.comp hs)).pow 2)
      (fun y => pow_ne_zero 2 (mul_ne_zero (hp y).ne' (Real.cosh_pos (s y)).ne'))
  have hz : Continuous (z v) := (Real.continuous_cosh.log (fun y => (Real.cosh_pos y).ne')).const_add v
  have hT : Continuous T := continuous_iff_continuousAt.2 (fun y => (T_hasDeriv y).continuousAt)
  have h1 := hL1.comp hz
  have h2 := hL2.comp hz
  exact ⟨((hL.comp hz).neg).rexp,h1,h2,(h2.mul (hT.pow 2)).add
    (h1.div (Real.continuous_cosh.pow 2) (fun y => pow_ne_zero _ (Real.cosh_pos _).ne')),
    h2.mul hT⟩

private theorem moment_bundle_bound (v₀ : ℝ) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ v ∈ Ioi (v₀-Real.log 2), ∀ y : ℝ,
      ‖A1 v y*W v y‖ ≤ B y ∧
      ‖A1 v y^2*W v y‖ ≤ B y ∧
      ‖A2 v y*W v y‖ ≤ B y ∧
      ‖(A1 v y^2-A2 v y)*W v y‖ ≤ B y := by
  let c := Real.exp v₀/4
  let U := 2/(1-Real.exp (-2*c))^3
  let D := 6/(1-Real.exp (-2*c))
  let C := U*(4*D^2+D)
  have hc : 0 < c := by unfold c; positivity
  have hc' : 0 < 1-Real.exp (-2*c) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hU : 0 < U := by unfold U; positivity
  have hD : 0 < D := by unfold D; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨fun y => C*Real.exp (-(c/2)*y^2),
    (integrable_exp_neg_mul_sq (b:=c/2) (by positivity)).const_mul C,?_⟩
  intro v hv y
  let x := s (z v y)
  have hx : x = Real.exp v*Real.cosh y/2 := by
    unfold x s z
    rw [Real.exp_add,Real.exp_log (Real.cosh_pos _)]
  have hv' : Real.exp (v₀-Real.log 2) < Real.exp v := Real.exp_lt_exp.2 hv
  rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2)] at hv'
  have hcx : c*Real.cosh y ≤ x := by
    rw [hx]
    unfold c
    linarith [mul_lt_mul_of_pos_right hv' (Real.cosh_pos y)]
  have hxc : c ≤ x := (by
    have HH := mul_le_mul_of_nonneg_left (Real.one_le_cosh y) hc.le
    simpa using HH : c≤c*Real.cosh y).trans hcx
  have hxp := hc.trans_le hxc
  have hW : W v y ≤ U*Real.exp (-2*x) := by
    rw [W_H,show Real.exp v*Real.cosh y = 2*x by rw [hx]; ring]
    have hh := H_exp_upper (2*c) (2*x) (by positivity)
      (mul_le_mul_of_nonneg_left hxc (by norm_num : (0:ℝ) ≤ 2))
    simpa only [U,neg_mul] using hh
  have hWp : 0 < W v y := by unfold W; positivity
  have hA1 : A1 v y ≤ D*x := by
    unfold A1 L1
    rw [mul_comm D x]
    exact mul_le_mul_of_nonneg_left (A_bound c x hc hxc) hxp.le
  have hA2 : A2 v y ≤ A1 v y := L2_le_L1 (z v y)
  have hA1p : 0 < A1 v y := L1_pos _
  have hA2p : 0 < A2 v y := L2_pos _
  have hun : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have ht : x*Real.exp (-x) ≤ 1 := by
    have hi := mul_le_mul_of_nonneg_right hun (Real.exp_pos (-x)).le
    simpa only [←Real.exp_add,add_neg_cancel,Real.exp_zero] using hi
  have hhalf : x/2 ≤ Real.exp (x/2) := by linarith [Real.add_one_le_exp (x/2)]
  have ht' : x*Real.exp (-x/2) ≤ 2 := by
    have hi := mul_le_mul_of_nonneg_right hhalf (Real.exp_pos (-x/2)).le
    rw [←Real.exp_add,show x/2 + -x/2=0 by ring, Real.exp_zero] at hi
    linarith
  have hsquare : x^2*Real.exp (-x) ≤ 4 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ x*Real.exp (-x/2) by positivity) ht' 2
    have hcalc : ((2:ℕ):ℝ)*(-x/2) = -x := by norm_num; ring
    rwa [mul_pow,← Real.exp_natCast_mul,hcalc,show (2:ℝ)^2=4 by norm_num] at hh
  have he (x : ℝ) : Real.exp (-2*x) = Real.exp (-x)*Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have H1 : A1 v y*W v y ≤ (U*D)*Real.exp (-x) := by
    calc
      _ ≤ (D*x)*(U*Real.exp (-2*x)) := mul_le_mul hA1 hW hWp.le (by positivity)
      _ = (U*D)*(x*Real.exp (-x))*Real.exp (-x) := by rw [he]; ring
      _ ≤ _ := by
        have H' := mul_le_mul_of_nonneg_left ht (show 0 ≤ U*D by positivity)
        exact mul_le_mul_of_nonneg_right (by simpa only [mul_one] using H') (Real.exp_pos _).le
  have H2 : A1 v y^2*W v y ≤ (U*(4*D^2))*Real.exp (-x) := by
    calc
      _ ≤ (D*x)^2*(U*Real.exp (-2*x)) := mul_le_mul
        (pow_le_pow_left₀ hA1p.le hA1 2) hW hWp.le (by positivity)
      _ = (U*D^2)*(x^2*Real.exp (-x))*Real.exp (-x) := by rw [he]; ring
      _ ≤ _ := by
        have H' := mul_le_mul_of_nonneg_left hsquare (show 0 ≤ U*D^2 by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have H3 : A2 v y*W v y ≤ (U*D)*Real.exp (-x) :=
    (mul_le_mul_of_nonneg_right hA2 hWp.le).trans H1
  have H4 : ‖(A1 v y^2-A2 v y)*W v y‖ ≤ C*Real.exp (-x) := by
    rw [sub_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ A1 v y^2*W v y),
      Real.norm_of_nonneg (by positivity : 0 ≤ A2 v y*W v y)]
    unfold C
    linarith
  have hU' : (U*D)*Real.exp (-x) ≤ C*Real.exp (-x) := by
    unfold C
    nlinarith [mul_nonneg (show 0 ≤ U*(4*D^2) by positivity) (Real.exp_pos (-x)).le]
  have hU'' : (U*(4*D^2))*Real.exp (-x) ≤ C*Real.exp (-x) := by
    unfold C
    nlinarith [mul_nonneg (show 0 ≤ U*D by positivity) (Real.exp_pos (-x)).le]
  have hdamp : -x ≤ -(c/2)*y^2 := by
    nlinarith [mul_nonneg hc.le (sub_nonneg.2 (cosh_lower_sq y))]
  have hfin : C*Real.exp (-x) ≤ C*Real.exp (-(c/2)*y^2) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hdamp) hC.le
  rw [Real.norm_of_nonneg (mul_nonneg hA1p.le hWp.le),
    Real.norm_of_nonneg (by positivity : 0 ≤ A1 v y^2*W v y),
    Real.norm_of_nonneg (mul_nonneg hA2p.le hWp.le)]
  exact ⟨H1.trans (hU'.trans hfin),H2.trans (hU''.trans hfin),H3.trans (hU'.trans hfin),H4.trans hfin⟩

private theorem moment_integrability (v : ℝ) :
    Integrable (W v) ∧ Integrable (fun y => A1 v y*W v y) ∧
    Integrable (fun y => A1 v y^2*W v y) ∧ Integrable (fun y => A2 v y*W v y) := by
  have constraint : v ∈ Ioi (v-Real.log 2) := by
    change v-Real.log 2 < v
    linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  obtain ⟨B,hB,h⟩ := moment_bundle_bound v
  obtain ⟨hW,h1,h2,_,_⟩ := cont_y v
  refine ⟨?_,hB.mono' (h1.mul hW).aestronglyMeasurable (Eventually.of_forall fun y => (h v constraint y).1),
     hB.mono' ((h1.pow 2).mul hW).aestronglyMeasurable (Eventually.of_forall fun y => (h v constraint y).2.1),
     hB.mono' (h2.mul hW).aestronglyMeasurable (Eventually.of_forall fun y => (h v constraint y).2.2.1)⟩
  rw [show W v = fun y => H (Real.exp v*Real.cosh y) from funext (W_H v)]
  exact S2_marginal_integrable _ (Real.exp_pos _)

theorem Z_hasDeriv (v : ℝ) : HasDerivAt Z (-E v) v := by
  obtain ⟨B,hB,h⟩ := moment_bundle_bound v
  have H' := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (F:=W) (F':=fun v y => -A1 v y*W v y) (s:=Ioi (v-Real.log 2)) (bound:=B)
    (Ioi_mem_nhds (by linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]))
    (Eventually.of_forall fun i => (cont_y i).1.aestronglyMeasurable)
    (moment_integrability v).1 (((cont_y v).2.1.neg).mul (cont_y v).1).aestronglyMeasurable
    (Eventually.of_forall fun y i hi => by simpa only [neg_mul,norm_neg] using (h i hi y).1) hB
    (Eventually.of_forall fun y i _ => W_v_hasDeriv i y)).2
  have he : (∫ y, -A1 v y*W v y) = -E v := by
    unfold E
    simp_rw [neg_mul]
    exact integral_neg _
  rw [he] at H'
  exact H'

theorem E_hasDeriv (v : ℝ) : HasDerivAt E (-Q v) v := by
  obtain ⟨B,hB,h⟩ := moment_bundle_bound v
  have hm (i : ℝ) : Continuous (fun y => (A1 i y^2-A2 i y)*W i y) :=
    (((cont_y i).2.1.pow 2).sub (cont_y i).2.2.1).mul (cont_y i).1
  have H' := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (F:=fun i y => A1 i y*W i y) (F':=fun v y => -((A1 v y)^2-A2 v y)*W v y)
    (s:=Ioi (v-Real.log 2)) (bound:=B)
    (Ioi_mem_nhds (by linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]))
    (Eventually.of_forall fun i => ((cont_y i).2.1.mul (cont_y i).1).aestronglyMeasurable)
    (moment_integrability v).2.1 (by
      change AEStronglyMeasurable (fun y => -((A1 v y)^2-A2 v y)*W v y) volume
      simp only [neg_mul]
      exact (hm v).neg.aestronglyMeasurable)
    (Eventually.of_forall fun y i hi => by simpa only [neg_mul,norm_neg] using (h i hi y).2.2.2) hB
    (Eventually.of_forall fun y i _ => A1W_hasDeriv i y)).2
  have he : (∫ y, -((A1 v y)^2-A2 v y)*W v y) = -Q v := by
    unfold Q
    simp_rw [neg_mul]
    exact integral_neg _
  rw [he] at H'
  exact H'

private theorem Vyy_pos (v y : ℝ) : 0 < Vyy v y := (rapidity_schur_strict v y).1

theorem Z_S2 (v : ℝ) : S2 (Real.exp v) = (1/2)*Z v := by
  rw [S2_marginal _ (Real.exp_pos _)]
  simp_rw [← W_H]
  rfl

private theorem Z_pos (v : ℝ) : 0 < Z v := by
  have h := S2_pos _ (Real.exp_pos v)
  rw [Z_S2] at h
  linarith

def Φ (v : ℝ) : ℝ := Real.log (S2 (Real.exp v))

def Φ1 (v : ℝ) : ℝ := -E v/Z v

def Φ2 (v : ℝ) : ℝ := Q v/Z v - (E v/Z v)^2

theorem Φ_hasDeriv (v : ℝ) : HasDerivAt Φ (Φ1 v) v := by
  have H' := (((Z_hasDeriv v).const_mul (1/2:ℝ)).log
    (mul_ne_zero (by norm_num) (Z_pos _).ne'))
  convert H' using 1
  · funext y
    rw [Φ,Z_S2]
  · unfold Φ1
    field_simp [(Z_pos v).ne']

theorem Φ1_hasDeriv (v : ℝ) : HasDerivAt Φ1 (Φ2 v) v := by
  convert (E_hasDeriv v).neg.div (Z_hasDeriv v) (Z_pos v).ne' using 1
  · rfl
  · unfold Φ2
    simp only [Pi.neg_apply]
    field_simp [(Z_pos v).ne']

theorem Φ2_strict (v : ℝ) : Φ2 v < 0 := by
  obtain ⟨hW,h1,h2,h3⟩ := moment_integrability v
  obtain ⟨hWc,h1c,h2c,hyc,hf1c⟩ := cont_y v
  have hp (y : ℝ) : 0 < W v y := by unfold W; positivity
  have hq (y : ℝ) : 0 < A2 v y-(Vvy v y)^2/Vyy v y :=
    (rapidity_schur_strict v y).2
  have hJ : Integrable (fun y => ((Vvy v y)^2/Vyy v y)*W v y) :=
    h3.mono' (((hf1c.pow 2).div hyc (fun y => (Vyy_pos _ _).ne')).mul hWc).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        have h0 : 0 ≤ (Vvy v y)^2/Vyy v y := div_nonneg (sq_nonneg _) (Vyy_pos _ _).le
        rw [Real.norm_of_nonneg (mul_nonneg h0 (hp y).le)]
        exact mul_le_mul_of_nonneg_right (by linarith [hq y]) (hp y).le)
  have HV := weighted_variance_real (V v) (Vy v) (Vyy v) (A1 v) (Vvy v)
    (V_y_hasDeriv v) (Vy_y_hasDeriv v) hyc (A1_y_hasDeriv v) hf1c (Vyy_pos v)
    hW (Z_pos v) h1 h2 hJ
  have hpD (y : ℝ) : 0 < A2 v y*W v y-((Vvy v y)^2/Vyy v y)*W v y := by
    rw [← sub_mul]
    exact mul_pos (hq y) (hp y)
  have hstrict : (∫ y, ((Vvy v y)^2/Vyy v y)*W v y) < ∫ y, A2 v y*W v y := by
    have hh : 0 < ∫ y, A2 v y*W v y-((Vvy v y)^2/Vyy v y)*W v y := by
      apply (integral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun y => (hpD y).le) (h3.sub hJ)).2
      have ht : Function.support (fun y => A2 v y*W v y-((Vvy v y)^2/Vyy v y)*W v y) = univ := by
        ext y; simp [(hpD y).ne']
      simp [ht]
    rw [integral_sub h3 hJ] at hh
    linarith
  have hQ : Q v = (∫ y, A1 v y^2*W v y)-(∫ y, A2 v y*W v y) := by
    unfold Q
    simp_rw [sub_mul]
    rw [integral_sub h2 h3]
  have HV' : (∫ y, A1 v y^2*W v y)-(E v)^2/Z v ≤
      ∫ y, ((Vvy v y)^2/Vyy v y)*W v y := HV
  unfold Φ2
  rw [show (E v/Z v)^2 = (E v^2/Z v)/Z v by field_simp [(Z_pos v).ne']]
  rw [← sub_div]
  apply div_neg_of_neg_of_pos _ (Z_pos v)
  linarith

theorem ratio_log_hasDeriv_strict (v : ℝ) :
    ∃ d < 0, HasDerivAt (fun u => ratio (Real.exp u)) d v := by
  have hmono : StrictAnti Φ1 := strictAnti_of_deriv_neg
    (fun u => by rw [(Φ1_hasDeriv u).deriv]; exact Φ2_strict u)
  have hv : v < v+Real.log 2 := by linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  let F := fun u => Real.exp (Φ (u+Real.log 2)-Φ u)
  have hEq (u : ℝ) : ratio (Real.exp u) = F u := by
    unfold F Φ ratio
    rw [Real.exp_sub,Real.exp_log (S2_pos _ (Real.exp_pos _)),Real.exp_log (S2_pos _ (Real.exp_pos _)),
      Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),mul_comm (Real.exp u) 2]
  have H' := ((((Φ_hasDeriv (v+Real.log 2)).comp v
    ((hasDerivAt_id v).add_const (Real.log 2))).sub (Φ_hasDeriv v))).exp
  refine ⟨F v*(Φ1 (v+Real.log 2)-Φ1 v),mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.2 (hmono hv)),?_⟩
  simp_rw [hEq]
  simpa only [F, Function.comp_def,id_eq,mul_one,Pi.sub_apply] using H'

theorem ratio_hasDeriv_strict (r : ℝ) (hr : 0 < r) :
    ∃ d < 0, HasDerivAt ratio d r := by
  obtain ⟨d,hd,H'⟩ := ratio_log_hasDeriv_strict (Real.log r)
  have h := H'.comp r (Real.hasDerivAt_log hr.ne')
  have he : ((fun u => ratio (Real.exp u)) ∘ Real.log) =ᶠ[𝓝 r] ratio := by
    filter_upwards [Ioi_mem_nhds hr] with u (hu : 0 < u)
    simp [Real.exp_log hu]
  refine ⟨d*r⁻¹,mul_neg_of_neg_of_pos hd (inv_pos.2 hr),?_⟩
  exact h.congr_of_eventuallyEq he.symm

#print axioms Φ2_strict
#print axioms ratio_log_hasDeriv_strict
#print axioms ratio_hasDeriv_strict
end SAQG.Full.Dynamics.RingS2
