import Gravity.MaterialCKRealCoupledPDE
import CK.InputRadius

/-! General finite-coordinate *actual autonomous analytic* quasilinear
Cauchy existence, not just a normalized formal solution. The original
analytic coefficient functions are recovered on the reached states.
Space, time and state share the extracted scale, so all first
derivatives transform with exactly s·s⁻¹=1. -/
open Finset Filter Set
open scoped BigOperators Topology
namespace SAQG.Sections.Gravity.MaterialCK
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
noncomputable section

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] [Nonempty κ]

abbrev ckAutonomousLocalRHS (t : σ)
    (A : κ→((σ⊕κ)→ℝ)→ℝ) (B : κ→σ→κ→((σ⊕κ)→ℝ)→ℝ)
    (U : κ→(σ→ℝ)→ℝ) (x : σ→ℝ) (α : κ) : ℝ :=
  A α (Sum.elim x fun β => U β x) +
    ∑ j ∈ (Finset.univ : Finset σ).erase t, ∑ β : κ,
      B α j β (Sum.elim x fun β => U β x) *
        deriv (fun z=>U β (Function.update x j z)) (x j)

private theorem ck_scale_update (v : ℝ) (x : σ→ℝ) (j : σ) (z : ℝ) :
    v • Function.update x j z = Function.update (v • x) j (v*z) := by
  ext i
  by_cases h : i=j
  · subst i
    simp
  · simp [Function.update_of_ne h]

private theorem ck_rescale_derivative (s : ℝ) (S : s≠0)
    (V : (σ→ℝ)→ℝ) (x : σ→ℝ) (j : σ) (d : ℝ)
    (H : HasDerivAt (fun z=>V (Function.update (s⁻¹ • x) j z)) d ((s⁻¹ • x) j)) :
    HasDerivAt (fun z=>s * V (s⁻¹ • Function.update x j z)) d (x j) := by
  have L : HasDerivAt (fun z : ℝ => s⁻¹*z) s⁻¹ (x j) := by
    simpa using (hasDerivAt_id (x j)).const_mul s⁻¹
  have D := (H.comp (x j) L).const_mul s
  have R : s * (d*s⁻¹)=d := by field_simp
  rw [R] at D
  exact D.congr_of_eventuallyEq (Eventually.of_forall fun z => by
    change s * V (s⁻¹ • Function.update x j z) =
      s * V (Function.update (s⁻¹ • x) j (s⁻¹*z))
    rw [ck_scale_update])

theorem actual_ck_coordinate_slice_hasDerivAt (V : (σ→ℝ)→ℝ) (x : σ→ℝ) (j : σ)
    (H : DifferentiableAt ℝ V x) :
    HasDerivAt (fun z=>V (Function.update x j z))
      (fderiv ℝ V x (Pi.single j 1)) (x j) := by
  let e : σ→ℝ := Pi.single j 1
  have E (z : ℝ) : Function.update x j z = x+(z-x j) • e := by
    funext i
    by_cases K : i=j
    · subst i
      simp [e]
    · simp [Function.update_of_ne K,e,Pi.single_eq_of_ne K]
  have G : HasDerivAt (fun z : ℝ => Function.update x j z) e (x j) := by
    have D := (((hasDerivAt_id (x j)).sub_const (x j)).smul_const e).const_add x
    simp only [id_eq,one_smul] at D
    exact D.congr_of_eventuallyEq (Eventually.of_forall E)
  exact H.hasFDerivAt.comp_hasDerivAt_of_eq (x j) G (by rw [Function.update_eq_self])

theorem actual_autonomous_coupled_classical_solution {t i₀ : σ} (J : i₀≠t)
    (A : κ→((σ⊕κ)→ℝ)→ℝ) (B : κ→σ→κ→((σ⊕κ)→ℝ)→ℝ)
    (An : ∀ i, AnalyticAt ℝ (A i) 0) (Bn : ∀ i j k, AnalyticAt ℝ (B i j k) 0)
    (Ax : ∀ i x, A i (ignoreCoordinate (Sum.inl t) x)=A i x)
    (Bx : ∀ i j k x, B i j k (ignoreCoordinate (Sum.inl t) x)=B i j k x) :
    ∃ U : κ→(σ→ℝ)→ℝ, (∀ α, AnalyticAt ℝ (U α) (0 : σ→ℝ)) ∧
      (∀ α x, x t=0 → U α x=0) ∧
      ∀ᶠ x in 𝓝 (0 : σ→ℝ), ∀ α,
        HasDerivAt (fun z=>U α (Function.update x t z))
          (ckAutonomousLocalRHS t A B U x α) (x t) := by
  obtain ⟨F,c,s,cp,sp,AS,BS,AC,BC,AM,BM⟩ :=
    actual_coupled_analytic_source_extract_and_dominate J A B An Bn Ax Bx
  let R : ℝ := 1/(2*max (Fintype.card (σ⊕κ):ℝ) 1)
  have R0 : 0<R := by
    have L : 0<max (Fintype.card (σ⊕κ):ℝ) 1 := zero_lt_one.trans_le (le_max_right _ _)
    positivity
  have SA (i : κ) : ckAbsAt (fun _=>R) (F.source i) :=
    bounded_input_coeff_common_abs_radius (F.source i) c cp.le (AC i)
  have SB (i : κ) (j : σ) (k : κ) : ckAbsAt (fun _=>R) (F.coefficient i j k) :=
    bounded_input_coeff_common_abs_radius (F.coefficient i j k) c cp.le (BC i j k)
  obtain ⟨q,q0,V,VA,V0,VP⟩ :=
    actual_normalized_coupled_classical_solution t i₀ J c cp.le F AM BM R R0 SA SB
  let Y : (σ→ℝ)→(σ⊕κ)→ℝ := fun x => Sum.elim x (fun β => V β x)
  have Y0 : Y 0=0 := by
    funext j
    cases j with
    | inl j => rfl
    | inr β => exact V0 β 0 rfl
  have CY : Tendsto Y (𝓝 0) (𝓝 0) := by
    have L : ContinuousAt Y (0 : σ→ℝ) := by
      apply continuousAt_pi.2
      intro j
      cases j with
      | inl j => exact (continuous_apply j).continuousAt
      | inr β => exact (VA β).continuousAt
    simpa only [ContinuousAt,Y0] using L
  have nx : ∀ᶠ x : σ→ℝ in 𝓝 0, ∀ j, |x j|<q := by
    filter_upwards [Metric.ball_mem_nhds (0 : σ→ℝ) q0] with x X j
    rw [Metric.mem_ball,dist_zero_right] at X
    have D := norm_le_pi_norm x j
    rw [Real.norm_eq_abs] at D
    exact D.trans_lt X
  have AE : ∀ᶠ x in 𝓝 0, ∀ α, A α (s • Y x) =
      (actualCoordinateMultilinearSeries (F.source α)).sum (Y x) := by
    exact CY.eventually (eventually_all.2 AS)
  have BE : ∀ᶠ x in 𝓝 0, ∀ α j β, B α j β (s • Y x) =
      (actualCoordinateMultilinearSeries (F.coefficient α j β)).sum (Y x) := by
    exact CY.eventually (eventually_all.2 fun α => eventually_all.2 fun j =>
      eventually_all.2 fun β => BS α j β)
  let AN := fun α y => A α (s • y)
  let BN := fun α j β y => B α j β (s • y)
  have PDE : ∀ᶠ x : σ→ℝ in 𝓝 0, ∀ α,
      HasDerivAt (fun z=>V α (Function.update x t z))
        (ckAutonomousLocalRHS t AN BN V x α) (x t) := by
    filter_upwards [nx,AE,BE] with x X AX BX α
    obtain ⟨M,D⟩ := VP x X
    have MC (i : σ⊕κ) : ‖Y x i‖≤R := by simpa only [Real.norm_eq_abs] using M i
    have S (j : κ) : ckEvalAt (Y x) (F.source j)=AN j (Y x) :=
      (ckEvalAt_eq_actual_series_sum (ckAbsAt_of_const_radius R0.le MC (SA j))).trans (AX j).symm
    have T (j : κ) (i : σ) (β : κ) : ckEvalAt (Y x) (F.coefficient j i β)=BN j i β (Y x) :=
      (ckEvalAt_eq_actual_series_sum (ckAbsAt_of_const_radius R0.le MC (SB j i β))).trans (BX j i β).symm
    change HasDerivAt _ (AN α (Y x)+∑ j∈(Finset.univ : Finset σ).erase t,∑ β : κ,
      BN α j β (Y x)*deriv (fun z=>V β (Function.update x j z)) (x j)) (x t)
    simp_rw [← S,← T]
    exact D α
  let U : κ→(σ→ℝ)→ℝ := fun α x => s*V α (s⁻¹ • x)
  let a : (σ→ℝ)→(σ→ℝ) := fun x => s⁻¹ • x
  have a0 : a 0=0 := smul_zero ..
  have aA : AnalyticAt ℝ a (0 : σ→ℝ) := by
    change AnalyticAt ℝ (fun x : σ→ℝ => s⁻¹ • x) 0
    fun_prop
  have aT : Tendsto a (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,a0] using aA.continuousAt
  refine ⟨U,?_,?_,?_⟩
  · intro α
    have VA' : AnalyticAt ℝ (V α) (a 0) := a0.symm ▸ VA α
    have C : AnalyticAt ℝ (fun x=>V α (a x)) (0 : σ→ℝ) := VA'.comp aA
    exact (analyticAt_const (v:=s)).mul C
  · intro α x Xt
    dsimp [U]
    rw [V0]
    · exact mul_zero s
    · simp [Xt]
  have VAN : ∀ᶠ y : σ→ℝ in 𝓝 0, ∀ β, AnalyticAt ℝ (V β) y :=
    eventually_all.2 fun β => (VA β).eventually_analyticAt
  filter_upwards [aT.eventually PDE,aT.eventually VAN] with x P Vx α
  have Yeq : s • Y (a x) = Sum.elim x (fun β=>U β x) := by
    funext k
    cases k with
    | inl j =>
      change s * (s⁻¹ * x j) = x j
      rw [← mul_assoc,mul_inv_cancel₀ sp.ne',one_mul]
    | inr β => rfl
  have DX (β : κ) (j : σ) :
      deriv (fun z=>U β (Function.update x j z)) (x j)=
        deriv (fun z=>V β (Function.update (a x) j z)) ((a x) j) := by
    have D := actual_ck_coordinate_slice_hasDerivAt (V β) (a x) j (Vx β).differentiableAt
    exact (ck_rescale_derivative s sp.ne' (V β) x j _ D).deriv.trans D.deriv.symm
  have D := ck_rescale_derivative s sp.ne' (V α) x t _ (P α)
  change HasDerivAt (fun z=>U α (Function.update x t z))
    (A α (s • Y (a x)) + ∑ j∈(Finset.univ : Finset σ).erase t,∑ β : κ,
      B α j β (s • Y (a x))*deriv (fun z=>V β (Function.update (a x) j z)) ((a x) j)) (x t) at D
  rw [Yeq] at D
  simpa only [ckAutonomousLocalRHS,DX] using D

end
end SAQG.Sections.Gravity.MaterialCK

#print axioms SAQG.Sections.Gravity.MaterialCK.actual_autonomous_coupled_classical_solution
#print axioms SAQG.Sections.Gravity.MaterialCK.actual_ck_coordinate_slice_hasDerivAt
