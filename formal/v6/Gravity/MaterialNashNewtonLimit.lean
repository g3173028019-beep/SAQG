import Gravity.MaterialNashNewtonCompletion
import Gravity.MaterialNashNewtonRecurrence

/-! Recover arbitrary smoothness of the actual torus limit from the
quantitatively smoothed residual recurrence. Residual bounds refer to
the genuine operator at the true partial-sum states, not to a formal solution.
The original application still must derive these one-step inequalities. -/
noncomputable section
open Finset Filter UnitAddTorus
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1350000

theorem summable_newton_negative_power (L : ℝ) (L₀ : 1<L) (s : ℝ) (S : 0<s) :
    Summable (fun n=>(newtonScale L n)^(-s)) := by
  have LP : 0<L := zero_lt_one.trans L₀
  have R : 0<L^(-s/2) := Real.rpow_pos_of_pos LP _
  have R' : L^(-s/2)<1 := by
    rw [←Real.rpow_zero L]
    exact Real.rpow_lt_rpow_of_exponent_lt L₀ (by linarith)
  refine ((summable_geometric_of_lt_one R.le R').mul_left (L^(-s))).of_nonneg_of_le
    (fun n=>Real.rpow_nonneg (zero_le_one.trans (newtonScale_gt_one L L₀ n).le) _) (fun n=>?_ )
  have Bern : 1+(n:ℝ)*(1/2)≤(3/2:ℝ)^n := by
    convert (one_add_mul_le_pow (show (-2:ℝ)≤1/2 by norm_num) n) using 1
    norm_num
  have H : (3/2:ℝ)^n*(-s)≤-s+(-s/2)*(n:ℝ) := by nlinarith [mul_le_mul_of_nonpos_right Bern (neg_nonpos.2 S.le)]
  unfold newtonScale
  rw [←Real.rpow_mul LP.le,←Real.rpow_mul_natCast LP.le,←Real.rpow_add LP]
  exact Real.rpow_le_rpow_of_exponent_le L₀.le H

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "T" => Torus ι

/-- Concrete correction series. The eₙ recurrence is independently
checked quantitatively before this theorem is applied. -/
theorem actual_newton_corrections_converge_all_grades
    (L : ℝ) (L₀ : 1<L) (e : ℕ→ℝ)
    (P : ∀ p : ℝ,∃ C≥0,∀ n,e n≤C*(newtonScale L n)^(-p))
    (v : ℕ→C(T,ℂ)) (V : ∀ n,TorusRapid (v n))
    (H : ∀ k : ℕ,∃ d C : ℝ,0≤C ∧ ∀ n,
      torusGrade k (v n)≤C*(newtonScale L n)^d*e n) :
    let f := ∑' n,v n
    TorusRapid f ∧ ContDiff ℝ ∞ (torusLift f) ∧
      ∀ k,Tendsto (fun n=>torusGrade k (f-∑ j∈range n,v j)) atTop (𝓝 0) := by
  have Q (k : ℕ) : Summable (fun n=>torusGrade k (v n)) := by
    obtain ⟨d,C,C₀,E⟩ := H k
    obtain ⟨K,K₀,F⟩ := P (d+1)
    refine ((summable_newton_negative_power L L₀ 1 one_pos).mul_left (C*K)).of_nonneg_of_le
      (fun n=>tsum_nonneg (torusGradeTerm_nonneg _ _)) (fun n=>?_ )
    let R := newtonScale L n
    have R₀ : 0<R := zero_lt_one.trans (newtonScale_gt_one L L₀ n)
    calc
      _ ≤ C*R^d*(K*R^(-(d+1))) := (E n).trans
        (mul_le_mul_of_nonneg_left (F n) (mul_nonneg C₀ (Real.rpow_nonneg R₀.le _)))
      _ = (C*K)*R^(-(1:ℝ)) := by
        rw [show C*R^d*(K*R^(-(d+1)))=(C*K)*(R^d*R^(-(d+1))) by ring,
          ←Real.rpow_add R₀,show d+ -(d+1)=-(1:ℝ) by ring]
  have D := actual_torus_newton_series_completes v V Q
  exact ⟨D.1,D.2.1,D.2.2.2⟩

theorem actual_newton_limit_solves_periodic_equation
    (L : ℝ) (L₀ : 1<L) (e : ℕ→ℝ)
    (P : ∀ p : ℝ,∃ C≥0,∀ n,e n≤C*(newtonScale L n)^(-p))
    (v : ℕ→C(T,ℂ)) (V : ∀ n,TorusRapid (v n))
    (H : ∀ k : ℕ,∃ d C : ℝ,0≤C ∧ ∀ n,
      torusGrade k (v n)≤C*(newtonScale L n)^d*e n)
    (F : C(T,ℂ)→C(T,ℂ)) (target : C(T,ℂ))
    (err : ∀ n,‖F (∑ j∈range n,v j)-target‖≤e n)
    (readback : ∀ f : C(T,ℂ), TorusRapid f →
      ∃ k C,0≤C ∧ ∀ n,
        ‖F f-F (∑ j∈range n,v j)‖≤C*torusGrade k (f-∑ j∈range n,v j)) :
    let f := ∑' n,v n
    ContDiff ℝ ∞ (torusLift f) ∧ F f=target := by
  intro f
  have W := actual_newton_corrections_converge_all_grades L L₀ e P v V H
  obtain ⟨k,C,C₀,R⟩ := readback f W.1
  obtain ⟨K,K₀,E⟩ := P 1
  have G : Tendsto (fun n=>K*(newtonScale L n)^(-(1:ℝ))) atTop (𝓝 0) :=
    (((summable_newton_negative_power L L₀ 1 one_pos).mul_left K).tendsto_atTop_zero)
  have J : Tendsto (fun n=>C*torusGrade k (f-∑ j∈range n,v j)+
      K*(newtonScale L n)^(-(1:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using ((W.2.2 k).const_mul C).add G
  have L' (n : ℕ) : ‖F f-target‖≤C*torusGrade k (f-∑ j∈range n,v j)+
      K*(newtonScale L n)^(-(1:ℝ)) :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (R n) ((err n).trans (E n)))
  have N : ‖F f-target‖≤0 := ge_of_tendsto J (Eventually.of_forall L')
  exact ⟨W.2.1,sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm N (norm_nonneg _)))⟩

#print axioms summable_newton_negative_power
#print axioms actual_newton_corrections_converge_all_grades
#print axioms actual_newton_limit_solves_periodic_equation
end SAQG.Sections.Gravity.MaterialNash
