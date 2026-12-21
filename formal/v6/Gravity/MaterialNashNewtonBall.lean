import Gravity.MaterialNashNewtonLimit

/-! The open-ball invariant for the actual derivative-loss iteration.
Stage hypotheses are required only when the true current state lies in the
opening; existence of a global residual path is not silently assumed. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 1250000

def newtonBase (L : ℝ) (n : ℕ) : ℝ := (newtonScale L n)^(1/6:ℝ)

theorem original_newton_base_gt_one (L : ℝ) (H : 1<L) (n : ℕ) :
    1<newtonBase L n := by
  unfold newtonBase
  simpa only [Real.one_rpow] using Real.rpow_lt_rpow zero_le_one (newtonScale_gt_one L H n)
    (by norm_num : (0:ℝ)<1/6)

theorem original_newton_base_outer_radius (L : ℝ) (H : 1<L) (n : ℕ) :
    newtonBase L n ^ (6:ℕ)=newtonScale L n := by
  have P := zero_lt_one.trans (newtonScale_gt_one L H n)
  unfold newtonBase
  rw [←Real.rpow_mul_natCast P.le,show (1/6:ℝ)*(↑(6:ℕ):ℝ)=1 by norm_num,Real.rpow_one]

theorem original_newton_base_previous_band (L : ℝ) (H : 1<L) (n : ℕ) :
    newtonBase L (n+1) ^ (4:ℕ)=newtonScale L n := by
  have P := zero_lt_one.trans (newtonScale_gt_one L H n)
  unfold newtonBase
  rw [newtonScale_succ L H n,←Real.rpow_mul_natCast (Real.rpow_nonneg P.le _),
    ←Real.rpow_mul P.le,show (3/2:ℝ)*((1/6)*(↑(4:ℕ):ℝ))=1 by norm_num,Real.rpow_one]

/-- All corrections below are summable uniformly from one initial radius;
no smallness of arbitrarily high grades enters the low-ball condition. -/
theorem original_newton_small_total_budget (B s ρ : ℝ) (B₀ : 0≤B) (S : 0<s) (R : 0<ρ) :
    ∀ᶠ L : ℝ in atTop, 1<L ∧ (∑' n,B*(newtonScale L n)^(-s))<ρ := by
  have ℓ : Tendsto (fun L : ℝ=>L^(-s)) atTop (𝓝 0) := tendsto_rpow_neg_atTop S
  have ℓ' : Tendsto (fun L : ℝ=>L^(-(s/2))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have lim : Tendsto (fun L : ℝ=>B*L^(-s)/(1-L^(-(s/2)))) atTop (𝓝 0) := by
    have D := (tendsto_const_nhds (x:=(1:ℝ))).sub ℓ'
    have N : 1-0≠(0:ℝ) := by norm_num
    have J := (ℓ.const_mul B).div D N
    change Tendsto (fun L : ℝ=>B*L^(-s)/(1-L^(-(s/2)))) atTop (𝓝 (B*0/(1-0))) at J
    simpa only [mul_zero,sub_zero,zero_div] using J
  filter_upwards [eventually_gt_atTop (1:ℝ),lim.eventually (gt_mem_nhds R)] with L L₀ H
  refine ⟨L₀,lt_of_le_of_lt ?_ H⟩
  have LP := zero_lt_one.trans L₀
  have R₀ : 0<L^(-(s/2)) := Real.rpow_pos_of_pos LP _
  have R₁ : L^(-(s/2))<1 := by
    rw [←Real.rpow_zero L]
    exact Real.rpow_lt_rpow_of_exponent_lt L₀ (by linarith)
  have S₀ : Summable (fun n=>B*(newtonScale L n)^(-s)) :=
    (summable_newton_negative_power L L₀ s S).mul_left _
  have S₁ := ((summable_geometric_of_lt_one R₀.le R₁).mul_left (L^(-s))).mul_left B
  calc
    _ ≤ ∑' n : ℕ,B*(L^(-s)*(L^(-(s/2)))^n) := S₀.tsum_le_tsum (fun n=>?_ ) S₁
    _ = _ := by rw [tsum_mul_left,tsum_mul_left,tsum_geometric_of_lt_one R₀.le R₁]; ring
  apply mul_le_mul_of_nonneg_left _ B₀
  have Bern : 1+(n:ℝ)*(1/2)≤(3/2:ℝ)^n := by
    convert (one_add_mul_le_pow (show (-2:ℝ)≤1/2 by norm_num) n) using 1
    norm_num
  have V : (3/2:ℝ)^n*(-s)≤-s+(-(s/2))*(n:ℝ) := by
    nlinarith [mul_le_mul_of_nonpos_right Bern (neg_nonpos.2 S.le)]
  unfold newtonScale
  rw [←Real.rpow_mul LP.le,←Real.rpow_mul_natCast LP.le,←Real.rpow_add LP]
  exact Real.rpow_le_rpow_of_exponent_le L₀.le V

private theorem local_newton_step_bound (L A b C D : ℝ) (L₀ : 1<L) (AB : 2*A<b)
    (C₀ : 0≤C) (D₀ : 0≤D) (small : (C+D)*L^(A-b/2)≤1)
    (n : ℕ) (s : ℝ) (S : 0≤s) (S' : s≤(newtonScale L n)^(-b)) :
    C*(newtonScale L n)^A*s^2+D*(newtonScale L n)^(A-2*b)≤
      (newtonScale L (n+1))^(-b) := by
  let N := newtonScale L n
  have N₀ := zero_lt_one.trans (newtonScale_gt_one L L₀ n)
  have LP := zero_lt_one.trans L₀
  have Co : (C+D)*N^(A-b/2)≤1 := by
    have H : N^(A-b/2)≤L^(A-b/2) := by
      rw [show A-b/2= -(b/2-A) by ring,Real.rpow_neg N₀.le,Real.rpow_neg LP.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos LP _)
        (Real.rpow_le_rpow LP.le (newtonScale_at_least_start L L₀ n) (by linarith))
    exact (mul_le_mul_of_nonneg_left H (add_nonneg C₀ D₀)).trans small
  have P : N^A*(N^(-b))^2=N^(A-2*b) := by
    rw [←Real.rpow_mul_natCast N₀.le,←Real.rpow_add N₀]
    congr 1
    push_cast
    ring
  calc
    _ ≤ C*N^A*(N^(-b))^2+D*N^(A-2*b) :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ S S' 2)
        (mul_nonneg C₀ (Real.rpow_nonneg N₀.le _))) le_rfl
    _ = ((C+D)*N^(A-b/2))*N^(-(3/2:ℝ)*b) := by
      rw [mul_assoc C,P,mul_assoc,←Real.rpow_add N₀]
      rw [show A-b/2+-(3/2:ℝ)*b=A-2*b by ring]
      ring
    _ ≤ N^(-(3/2:ℝ)*b) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right Co (Real.rpow_nonneg N₀.le _)
    _ = _ := by rw [newtonScale_succ L L₀ n,←Real.rpow_mul N₀.le]; congr 1; ring

theorem actual_newton_open_ball_invariant
    (L A b B s ρ C D : ℝ) (L₀ : 1<L) (AB : 2*A<b) (C₀ : 0≤C) (D₀ : 0≤D)
    (B₀ : 0≤B) (S : 0<s) (budget : (∑' n,B*(newtonScale L n)^(-s))<ρ)
    (small : (C+D)*L^(A-b/2)≤1)
    (state error : ℕ→ℝ) (nE : ∀ n,0≤error n) (Z : state 0≤0) (E : error 0≤L^(-b))
    (localized : ∀ n,state n<ρ → error n≤(newtonScale L n)^(-b) →
      state (n+1)≤state n+B*(newtonScale L n)^(-s) ∧
      error (n+1)≤C*(newtonScale L n)^A*(error n)^2+D*(newtonScale L n)^(A-2*b)) :
    ∀ n,state n<ρ ∧ error n≤(newtonScale L n)^(-b) := by
  let v : ℕ→ℝ := fun n=>B*(newtonScale L n)^(-s)
  have V : Summable v := (summable_newton_negative_power L L₀ s S).mul_left B
  have VN (n : ℕ) : 0≤v n := mul_nonneg B₀
    (Real.rpow_nonneg (zero_le_one.trans (newtonScale_gt_one L L₀ n).le) _)
  have R (n : ℕ) : (∑ j∈range n,v j)<ρ := (V.sum_le_tsum _ (fun j _=>VN j)).trans_lt budget
  have H (n : ℕ) : state n≤∑ j∈range n,v j ∧ error n≤(newtonScale L n)^(-b) := by
    induction n with
    | zero =>
      simpa only [sum_range_zero,newtonScale,pow_zero,Real.rpow_one] using And.intro Z E
    | succ n IH =>
      obtain ⟨hs,he⟩ := localized n (IH.1.trans_lt (R n)) IH.2
      constructor
      · rw [sum_range_succ]
        exact hs.trans (add_le_add IH.1 le_rfl)
      · exact he.trans (local_newton_step_bound L A b C D L₀ AB C₀ D₀ small n _ (nE n) IH.2)
  exact fun n=>⟨(H n).1.trans_lt (R n),(H n).2⟩

#print axioms original_newton_base_outer_radius
#print axioms original_newton_base_previous_band
#print axioms original_newton_small_total_budget
#print axioms actual_newton_open_ball_invariant
end SAQG.Sections.Gravity.MaterialNash
