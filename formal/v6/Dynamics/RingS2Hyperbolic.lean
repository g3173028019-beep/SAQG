import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Local exact hyperbolic strictness in the manuscript proof of the
S₂ ratio. Nothing about preservation under marginalization is assumed. -/
noncomputable section
open Set Filter
open scoped Topology
namespace SAQG.Full.Dynamics.RingS2

def H (t : ℝ) : ℝ := Real.cosh (t/2)/(4*Real.sinh (t/2)^3)

def L (v : ℝ) : ℝ := -Real.log (H (Real.exp v))

def s (v : ℝ) : ℝ := Real.exp v/2

def A (x : ℝ) : ℝ := 3*(Real.cosh x/Real.sinh x)-Real.sinh x/Real.cosh x

def L1 (v : ℝ) : ℝ := s v * A (s v)

def B (x : ℝ) : ℝ := Real.sinh x*Real.cosh x*(3+2*Real.sinh x^2)
  - x*(3+4*Real.sinh x^2)

def L2 (v : ℝ) : ℝ := s v*B (s v)/(Real.sinh (s v)*Real.cosh (s v))^2

theorem H_pos {t : ℝ} (ht : 0 < t) : 0 < H t := by
  unfold H
  exact div_pos (Real.cosh_pos _) (mul_pos (by norm_num)
    (pow_pos (Real.sinh_pos_iff.2 (by linarith)) _))

private theorem s_pos (v : ℝ) : 0 < s v := by unfold s; positivity

private theorem s_hasDeriv (v : ℝ) : HasDerivAt s (s v) v :=
  (Real.hasDerivAt_exp v).div_const 2

theorem L_exp_neg (v : ℝ) : Real.exp (-L v) = H (Real.exp v) := by
  unfold L
  rw [neg_neg,Real.exp_log (H_pos (Real.exp_pos _))]

theorem A_pos {x : ℝ} (hx : 0 < x) : 0 < A x := by
  have hs := Real.sinh_pos_iff.2 hx
  have hc := Real.cosh_pos x
  have eq : A x = (3+2*Real.sinh x^2)/(Real.sinh x*Real.cosh x) := by
    unfold A
    field_simp
    nlinarith [Real.cosh_sq_sub_sinh_sq x]
  rw [eq]
  positivity

theorem L1_pos (v : ℝ) : 0 < L1 v := mul_pos (s_pos v) (A_pos (s_pos v))

theorem L_hasDeriv (v : ℝ) : HasDerivAt L (L1 v) v := by
  have hs := Real.sinh_pos_iff.2 (s_pos v)
  have hc := Real.cosh_pos (s v)
  have hL (v : ℝ) : L v =
      Real.log 4 + 3*Real.log (Real.sinh (s v)) - Real.log (Real.cosh (s v)) := by
    have hs' := Real.sinh_pos_iff.2 (s_pos v)
    have hc' := Real.cosh_pos (s v)
    unfold L H
    change -Real.log (Real.cosh (s v)/(4*Real.sinh (s v)^3)) = _
    rw [Real.log_div hc'.ne' (by positivity : (4*Real.sinh (s v)^3 : ℝ) ≠ 0),
      Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (pow_ne_zero _ hs'.ne'), Real.log_pow]
    ring
  rw [show L = (fun u => Real.log 4 + 3*Real.log (Real.sinh (s u)) - Real.log (Real.cosh (s u))) from funext hL]
  have hS := ((s_hasDeriv v).sinh.log hs.ne').const_mul 3
  have hC := (s_hasDeriv v).cosh.log hc.ne'
  convert ((hS.const_add (Real.log 4)).sub hC) using 1
  unfold L1 A
  ring

private theorem A_hasDeriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt A (-3/(Real.sinh x)^2-1/(Real.cosh x)^2) x := by
  have hs := (Real.sinh_pos_iff.2 hx).ne'
  have hc := (Real.cosh_pos x).ne'
  have hS := Real.hasDerivAt_sinh x
  have hC := Real.hasDerivAt_cosh x
  have hg := ((hC.div hS hs).const_mul 3).sub (hS.div hC hc)
  convert hg using 1
  · rfl
  · simp only [← pow_two]
    have h : Real.sinh x^2-Real.cosh x^2 = -1 := by linarith [Real.cosh_sq_sub_sinh_sq x]
    rw [Real.cosh_sq_sub_sinh_sq x,h]
    ring

private theorem B_pos {x : ℝ} (hx : 0 < x) : 0 < B x := by
  let f := fun y : ℝ => Real.sinh y*Real.cosh y-y
  have hf (y : ℝ) : HasDerivAt f (2*Real.sinh y^2) y := by
    convert (((Real.hasDerivAt_sinh y).mul (Real.hasDerivAt_cosh y)).sub
      (hasDerivAt_id y)) using 1
    · rfl
    · change 2*Real.sinh y^2 = Real.cosh y*Real.cosh y+Real.sinh y*Real.sinh y-1
      simp only [← pow_two]
      linarith [Real.cosh_sq_sub_sinh_sq y]
  have hmono : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun y _ => (hf y).continuousAt.continuousWithinAt)
    intro y hy
    rw [interior_Ici] at hy
    rw [(hf y).deriv]
    exact mul_pos (by norm_num) (pow_pos (Real.sinh_pos_iff.2 hy) _)
  have hfp (y : ℝ) (hy : 0 < y) : 0 < f y := by
    have h := hmono (show (0:ℝ) ∈ Ici 0 from (le_rfl : (0:ℝ) ≤ 0)) (show y ∈ Ici 0 from hy.le) hy
    simpa [f] using h
  have hB (y : ℝ) : HasDerivAt B (8*Real.sinh y*Real.cosh y*f y) y := by
    have hs := Real.hasDerivAt_sinh y
    have hc := Real.hasDerivAt_cosh y
    have ht := (((hs.mul hc).mul (((hs.pow 2).const_mul 2).const_add 3)).sub
      ((hasDerivAt_id y).mul (((hs.pow 2).const_mul 4).const_add 3)))
    convert ht using 1
    · funext z
      simp [B,id]
    · unfold f
      simp
      have he : Real.cosh y^2 = Real.sinh y^2+1 := by linarith [Real.cosh_sq_sub_sinh_sq y]
      linear_combination (2*Real.sinh y^2-3)*he
  have hm : StrictMonoOn B (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun y _ => (hB y).continuousAt.continuousWithinAt)
    intro y hy
    rw [interior_Ici] at hy
    rw [(hB y).deriv]
    exact mul_pos (by positivity [Real.sinh_pos_iff.2 hy,Real.cosh_pos y]) (hfp y hy)
  have ht := hm (show (0:ℝ) ∈ Ici 0 from (le_rfl : (0:ℝ) ≤ 0)) (show x ∈ Ici 0 from hx.le) hx
  simpa [B] using ht

theorem L1_hasDeriv (v : ℝ) : HasDerivAt L1 (L2 v) v := by
  have hs : 0 < Real.sinh (s v) := Real.sinh_pos_iff.2 (s_pos v)
  have hc := Real.cosh_pos (s v)
  have hg := (s_hasDeriv v).mul ((A_hasDeriv (s v) (s_pos v)).comp v (s_hasDeriv v))
  convert hg using 1
  · rfl
  · unfold L2 A B
    simp only [Function.comp_apply]
    field_simp
    have he : Real.cosh (s v)^2 = Real.sinh (s v)^2+1 := by linarith [Real.cosh_sq_sub_sinh_sq (s v)]
    linear_combination (3*s v*Real.sinh (s v)*Real.cosh (s v) - 3*s v^2) * (-he)

theorem L2_pos (v : ℝ) : 0 < L2 v := by
  unfold L2
  exact div_pos (mul_pos (s_pos v) (B_pos (s_pos v)))
    (pow_pos (mul_pos (Real.sinh_pos_iff.2 (s_pos v)) (Real.cosh_pos _)) _)

/-- Exact positive Schur complement of the two-variable rapidity
potential. The partials of `L(v+log(cosh y))` are supplied below. -/
theorem rapidity_schur_strict (v y : ℝ) :
    let z := v+Real.log (Real.cosh y)
    let T := Real.sinh y/Real.cosh y
    let C := (Real.cosh y)^2
    let Vyy := L2 z * T^2 + L1 z/C
    0 < Vyy ∧ 0 < L2 z - (L2 z*T)^2/Vyy := by
  intro z T C Vyy
  have h1 := L1_pos z
  have h2 := L2_pos z
  have hc : 0 < C := pow_pos (Real.cosh_pos _) _
  have hym : 0 < Vyy := add_pos_of_nonneg_of_pos (mul_nonneg h2.le (sq_nonneg T)) (div_pos h1 hc)
  refine ⟨hym,sub_pos.2 ((div_lt_iff₀ hym).2 ?_)⟩
  have h := mul_pos h2 (div_pos h1 hc)
  dsimp only [Vyy]
  nlinarith

#print axioms L_hasDeriv
#print axioms L1_hasDeriv
#print axioms L2_pos
#print axioms rapidity_schur_strict
end SAQG.Full.Dynamics.RingS2
