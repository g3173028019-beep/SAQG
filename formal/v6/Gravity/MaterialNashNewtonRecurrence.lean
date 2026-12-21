import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! Quantitative convergence core of the doubly smoothed Newton scheme.
The geometric operator still must supply its actual one-step inequality;
this lemma cannot be read as a surjectivity premise or theorem about smooth lifts. -/
noncomputable section
open Filter
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 1000000

def newtonScale (L : ℝ) (n : ℕ) : ℝ := L ^ ((3/2:ℝ)^n)
def newtonBoost (A b : ℝ) (j : ℕ) : ℝ := 2*A+(4/3:ℝ)^j*(b-2*A)

theorem newtonScale_at_least_start (L : ℝ) (L₀ : 1<L) (n : ℕ) :
    L≤newtonScale L n := by
  unfold newtonScale
  conv_lhs => rw [←Real.rpow_one L]
  exact Real.rpow_le_rpow_of_exponent_le L₀.le (one_le_pow₀ (by norm_num))

theorem newtonScale_gt_one (L : ℝ) (L₀ : 1<L) (n : ℕ) :
    1<newtonScale L n := L₀.trans_le (newtonScale_at_least_start L L₀ n)

theorem newtonScale_succ (L : ℝ) (L₀ : 1<L) (n : ℕ) :
    newtonScale L (n+1)=(newtonScale L n)^(3/2:ℝ) := by
  simp only [newtonScale,pow_succ]
  rw [Real.rpow_mul (by positivity : 0≤L)]

private theorem scale_zero (L : ℝ) : newtonScale L 0=L := by
  simp [newtonScale]

private theorem recurrence_power (L : ℝ) (L₀ : 1<L) (n : ℕ) (p : ℝ) :
    (newtonScale L (n+1))^(-(2/3:ℝ)*p)=(newtonScale L n)^(-p) := by
  rw [newtonScale_succ L L₀ n,←Real.rpow_mul (zero_le_one.trans
    (newtonScale_gt_one L L₀ n).le)]
  congr 1
  ring

private theorem quadratic_power (x A b K : ℝ) (hx : 0<x) :
    x^A*(K*x^(-b))^2=K^2*x^(A-2*b) := by
  rw [mul_pow,←Real.rpow_mul_natCast (by positivity : 0≤x)]
  norm_num only [Nat.cast_ofNat]
  rw [show (-b)*(2:ℝ)= -(2*b) by ring]
  rw [mul_left_comm,←Real.rpow_add hx]
  ring_nf

/-- The one smallness test is at the first scale, and extends to every
iteration by monotone decrease of the coefficient. -/
theorem newton_initial_quadratic_decay
    (L A b C D : ℝ) (L₀ : 1<L) (AB : 2*A<b) (C₀ : 0≤C) (D₀ : 0≤D)
    (Csmall : (C+D)*L^(A-b/2)≤1) (e : ℕ→ℝ) (E : ∀ n,0≤e n)
    (E₀ : e 0≤L^(-b))
    (step : ∀ n,e (n+1)≤C*(newtonScale L n)^A*(e n)^2+D*(newtonScale L n)^(A-2*b)) :
    ∀ n,e n≤(newtonScale L n)^(-b) := by
  intro n
  induction n with
  | zero => rwa [scale_zero]
  | succ n IH =>
    let N := newtonScale L n
    have N₀ : 0<N := zero_lt_one.trans (newtonScale_gt_one L L₀ n)
    have P : N^A*(N^(-b))^2=N^(A-2*b) := by
      simpa only [one_mul,one_pow] using quadratic_power N A b 1 N₀
    have B : (C+D)*N^(A-b/2)≤1 := by
      have H : N^(A-b/2)≤L^(A-b/2) := by
        rw [show A-b/2= -(b/2-A) by ring,Real.rpow_neg N₀.le,Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (zero_lt_one.trans L₀) _)
          (Real.rpow_le_rpow (zero_lt_one.trans L₀).le
            (newtonScale_at_least_start L L₀ n) (by linarith))
      exact (mul_le_mul_of_nonneg_left H (add_nonneg C₀ D₀)).trans Csmall
    calc
      e (n+1) ≤ C*N^A*(e n)^2+D*N^(A-2*b) := step n
      _ ≤ C*N^A*(N^(-b))^2+D*N^(A-2*b) :=
        add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (E n) IH 2)
          (mul_nonneg C₀ (Real.rpow_nonneg N₀.le _))) _
      _ = ((C+D)*N^(A-b/2))*N^(-(3/2:ℝ)*b) := by
        rw [mul_assoc C,P,mul_assoc,←Real.rpow_add N₀]
        have H : A-b/2+-(3/2:ℝ)*b=A-2*b := by ring
        rw [H]
        ring
      _ ≤ N^(-(3/2:ℝ)*b) := by simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right B (Real.rpow_nonneg N₀.le (-(3/2:ℝ)*b)))
      _ = (newtonScale L (n+1))^(-b) := by
        rw [newtonScale_succ L L₀ n,←Real.rpow_mul N₀.le]
        congr 1
        ring

/-- Each bootstrap improves the exponent from b to 4b/3−2A/3,
with an arbitrary new constant but no new smallness requirement. -/
theorem newton_improve_residual_exponent
    (L A b C : ℝ) (L₀ : 1<L) (AB : 2*A<b) (A₀ : 0≤A) (C₀ : 0≤C)
    (e : ℕ→ℝ) (E : ∀ n,0≤e n)
    (step : ∀ (p : ℝ),0≤p → ∃ D≥0,∀ n,
      e (n+1)≤C*(newtonScale L n)^A*(e n)^2+D*(newtonScale L n)^(-p))
    (K : ℝ) (_K₀ : 0≤K) (known : ∀ n,e n≤K*(newtonScale L n)^(-b)) :
    ∃ K'≥0,∀ n,e n≤K'*(newtonScale L n)^(-((2/3:ℝ)*(2*b-A))) := by
  let p := 2*b-A
  let B := (2/3:ℝ)*p
  have p₀ : 0≤p := by unfold p; linarith
  obtain ⟨D,D₀,T⟩ := step p p₀
  let K' := max (C*K^2+D) (e 0*L^B)
  have K'₀ : 0≤K' := le_trans (by positivity) (le_max_left _ _)
  refine ⟨K',K'₀,?_⟩
  intro n
  change e n≤K'*(newtonScale L n)^(-B)
  cases n with
  | zero =>
    rw [scale_zero]
    calc
      e 0=(e 0*L^B)*L^(-B) := by
        rw [mul_assoc,←Real.rpow_add (zero_lt_one.trans L₀),add_neg_cancel,Real.rpow_zero,mul_one]
      _ ≤ K'*L^(-B) := mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (zero_lt_one.trans L₀).le _)
  | succ n =>
    let N := newtonScale L n
    have N₀ : 0<N := zero_lt_one.trans (newtonScale_gt_one L L₀ n)
    rw [show -B=-(2/3:ℝ)*p by unfold B; ring,recurrence_power L L₀ n p]
    calc
      e (n+1) ≤ C*N^A*(e n)^2+D*N^(-p) := T n
      _ ≤ C*N^A*(K*N^(-b))^2+D*N^(-p) :=
        add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (E n) (known n) 2)
          (mul_nonneg C₀ (Real.rpow_nonneg N₀.le _))) _
      _ = (C*K^2+D)*N^(-p) := by
        rw [mul_assoc C,quadratic_power N A b K N₀,show A-2*b= -p by unfold p; ring]
        ring
      _ ≤ K'*N^(-p) := mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg N₀.le _)

/-- All finite decay powers are obtained from a single exponent strictly
above twice the loss exponent. This is the bootstrap needed for smooth,
not merely finite-regularity, Newton convergence. -/
theorem newton_residual_decays_in_all_powers
    (L A b C : ℝ) (L₀ : 1<L) (AB : 2*A<b) (A₀ : 0≤A) (C₀ : 0≤C)
    (e : ℕ→ℝ) (E : ∀ n,0≤e n)
    (step : ∀ (p : ℝ),0≤p → ∃ D≥0,∀ n,
      e (n+1)≤C*(newtonScale L n)^A*(e n)^2+D*(newtonScale L n)^(-p))
    (K : ℝ) (K₀ : 0≤K) (known : ∀ n,e n≤K*(newtonScale L n)^(-b)) :
    ∀ p : ℝ, ∃ M≥0,∀ n,e n≤M*(newtonScale L n)^(-p) := by
  let β := newtonBoost A b
  have β₀ : β 0=b := by simp [β,newtonBoost]
  have β₁ (j : ℕ) : 2*A<β j := by
    unfold β newtonBoost
    have P := mul_pos (pow_pos (by norm_num : (0:ℝ)<4/3) j) (sub_pos.2 AB)
    linarith
  have βs (j : ℕ) : β (j+1)=(2/3:ℝ)*(2*β j-A) := by
    simp only [β,newtonBoost,pow_succ]
    ring
  have induct (j : ℕ) : ∃ M≥0, ∀ n,e n≤M*(newtonScale L n)^(-β j) := by
    induction j with
    | zero => rw [β₀]; exact ⟨K,K₀,known⟩
    | succ j H =>
      obtain ⟨M,M₀,D⟩ := H
      rw [βs]
      exact newton_improve_residual_exponent L A (β j) C L₀ (β₁ j) A₀ C₀ e E step M M₀ D
  have B : Tendsto β atTop atTop := by
    have W := Filter.Tendsto.atTop_mul_const (sub_pos.2 AB)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4/3))
    exact tendsto_atTop_mono (fun j=>by
      change (4/3:ℝ)^j*(b-2*A)≤2*A+(4/3:ℝ)^j*(b-2*A)
      linarith) W
  intro p
  obtain ⟨j,J⟩ := (tendsto_atTop.1 B p).exists
  obtain ⟨M,M₀,D⟩ := induct j
  refine ⟨M,M₀,fun n=>(D n).trans (mul_le_mul_of_nonneg_left ?_ M₀)⟩
  exact Real.rpow_le_rpow_of_exponent_le (newtonScale_gt_one L L₀ n).le (by linarith)

#print axioms newtonScale_succ
#print axioms newton_initial_quadratic_decay
#print axioms newton_improve_residual_exponent
#print axioms newton_residual_decays_in_all_powers
end SAQG.Sections.Gravity.MaterialNash
