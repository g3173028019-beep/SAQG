import Gravity.MaterialCKFormalNormal

/-! The genuine finite coupled quasilinear formal Picard map.
Its same native substitutions preserve lower normal layers; only
normal integration advances the layer. Existence of the formal
coefficient solution below is not asserted to imply analytic existence. -/
open scoped BigOperators
open MvPowerSeries
namespace SAQG.Sections.Gravity.MaterialCK
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ]

def AgreeNormal (t : σ) (n : ℕ) (f g : MvPowerSeries σ ℝ) : Prop :=
  ∀ d : σ→₀ℕ, d t<n → coeff d f=coeff d g

omit [Fintype σ] in
theorem agreeNormal_iff_order (t : σ) (n : ℕ) (f g : MvPowerSeries σ ℝ) :
    AgreeNormal t n f g ↔ (n:ℕ∞)≤(f-g).weightedOrder (normalWeight t) := by
  constructor
  · intro H
    apply nat_le_weightedOrder
    intro d D
    rw [normal_weight_read] at D
    rw [map_sub, H d D,sub_self]
  · intro H d D
    apply coeff_eq_of_lt_weightedOrder_sub (normalWeight t)
    refine lt_of_lt_of_le ?_ H
    rw [normal_weight_read,Nat.cast_lt]
    exact D

omit [Fintype σ] [DecidableEq σ] in
theorem AgreeNormal.add {t : σ} {n : ℕ} {a b c d : MvPowerSeries σ ℝ}
    (H : AgreeNormal t n a b) (K : AgreeNormal t n c d) :
    AgreeNormal t n (a+c) (b+d) := by
  intro i I
  rw [map_add,map_add,H i I,K i I]

omit [Fintype σ] [DecidableEq σ] in
theorem AgreeNormal.mul {t : σ} {n : ℕ} {a b c d : MvPowerSeries σ ℝ}
    (H : AgreeNormal t n a b) (K : AgreeNormal t n c d) :
    AgreeNormal t n (a*c) (b*d) := by
  classical
  intro e E
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have P := congrArg (fun x : σ→₀ℕ => x t) (Finset.mem_antidiagonal.1 hp)
  rw [add_apply] at P
  rw [H _ (by omega), K _ (by omega)]

omit [Fintype σ] [DecidableEq σ] in
theorem AgreeNormal.sum {α : Type*} {t : σ} {n : ℕ}
    (s : Finset α) (a b : α→MvPowerSeries σ ℝ)
    (H : ∀ i∈s, AgreeNormal t n (a i) (b i)) :
    AgreeNormal t n (∑ i∈s,a i) (∑ i∈s,b i) := by
  intro d h
  simp only [map_sum]
  exact Finset.sum_congr rfl (fun i hi => H i hi d h)

abbrev FormalVector (σ κ : Type*) := κ→MvPowerSeries σ ℝ

structure CoupledQuasilinearSeries (σ κ : Type*) where
  source : κ → MvPowerSeries (σ ⊕ κ) ℝ
  coefficient : κ → σ → κ → MvPowerSeries (σ ⊕ κ) ℝ

def ckArguments (u : FormalVector σ κ) : σ⊕κ→MvPowerSeries σ ℝ := Sum.elim X u

def formalQRight (t : σ) (F : CoupledQuasilinearSeries σ κ) (u : FormalVector σ κ) :
    FormalVector σ κ := fun α =>
  subst (ckArguments u) (F.source α) +
    ∑ i ∈ (Finset.univ : Finset σ).erase t,
      ∑ β : κ, subst (ckArguments u) (F.coefficient α i β) * pderiv i (u β)

def formalQPicard (t : σ) (F : CoupledQuasilinearSeries σ κ) (u : FormalVector σ κ) :
    FormalVector σ κ := fun α => timePrimitive t (formalQRight t F u α)

def ZeroNormalSlice (t : σ) (u : FormalVector σ κ) : Prop :=
  ∀ α d, d t=0 → coeff d (u α)=0

theorem formal_q_picard_initial_zero (t : σ) (F : CoupledQuasilinearSeries σ κ)
    (u : FormalVector σ κ) : ZeroNormalSlice t (formalQPicard t F u) :=
  fun _ _ D => timePrimitive_initial_plane_zero t _ D

omit [Fintype σ] [DecidableEq σ] [Fintype κ] in
private theorem formal_arguments_constant_zero (t : σ) (u : FormalVector σ κ)
    (Z : ZeroNormalSlice t u) (i : σ⊕κ) : constantCoeff (ckArguments u i)=0 := by
  cases i with
  | inl i => simp [ckArguments]
  | inr α =>
      change constantCoeff (u α)=0
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact Z α 0 rfl

theorem actual_quasilinear_formal_picard_advances_normal_agreement
    (t : σ) (F : CoupledQuasilinearSeries σ κ) (u v : FormalVector σ κ) (n : ℕ)
    (U : ZeroNormalSlice t u) (V : ZeroNormalSlice t v)
    (H : ∀ α, AgreeNormal t n (u α) (v α)) :
    ∀ α, AgreeNormal t (n+1) (formalQPicard t F u α) (formalQPicard t F v α) := by
  have substep (f : MvPowerSeries (σ⊕κ) ℝ) :
      AgreeNormal t n (subst (ckArguments u) f) (subst (ckArguments v) f) := by
    rw [agreeNormal_iff_order]
    apply actual_formal_substitution_preserves_weighted_agreement (normalWeight t) f
      (ckArguments u) (ckArguments v) n (formal_arguments_constant_zero t u U)
      (formal_arguments_constant_zero t v V)
    intro i
    cases i with
    | inl i => simp [ckArguments]
    | inr α => exact (agreeNormal_iff_order t n (u α) (v α)).1 (H α)
  have tangent (i : σ) (it : i≠t) (α : κ) :
      AgreeNormal t n (pderiv i (u α)) (pderiv i (v α)) := by
    rw [agreeNormal_iff_order]
    exact actual_tangential_derivative_preserves_normal_agreement t i it (u α) (v α) n
      ((agreeNormal_iff_order t n (u α) (v α)).1 (H α))
  intro α
  rw [formalQPicard,agreeNormal_iff_order]
  apply actual_formal_normal_integral_raises_agreement t
  apply (agreeNormal_iff_order t n _ _).1
  unfold formalQRight
  apply (substep _).add
  exact AgreeNormal.sum _ _ _ fun i hi =>
    AgreeNormal.sum _ _ _ fun β _ =>
      (substep _).mul (tangent i (Finset.ne_of_mem_erase hi) β)

def formalQSequence (t : σ) (F : CoupledQuasilinearSeries σ κ) :
    ℕ→FormalVector σ κ
  | 0 => 0
  | n+1 => formalQPicard t F (formalQSequence t F n)

private theorem formal_q_sequence_zero (t : σ) (F : CoupledQuasilinearSeries σ κ) :
    ∀ n, ZeroNormalSlice t (formalQSequence t F n)
  | 0 => fun _ _ _ => by simp [formalQSequence]
  | n+1 => formal_q_picard_initial_zero t F (formalQSequence t F n)

private theorem formal_q_sequence_adjacent (t : σ) (F : CoupledQuasilinearSeries σ κ) :
    ∀ n α, AgreeNormal t (n+1) (formalQSequence t F (n+1) α) (formalQSequence t F n α)
  | 0 => fun α d D => by
      have Z : d t=0 := Nat.lt_one_iff.mp D
      rw [formal_q_sequence_zero t F 1 α d Z]
      simp [formalQSequence]
  | n+1 => actual_quasilinear_formal_picard_advances_normal_agreement t F _ _ _
      (formal_q_sequence_zero t F (n+1)) (formal_q_sequence_zero t F n)
      (formal_q_sequence_adjacent t F n)

private theorem formal_q_sequence_stable (t : σ) (F : CoupledQuasilinearSeries σ κ)
    (α : κ) (d : σ→₀ℕ) {n N : ℕ} (h : d t≤n) (v : n≤N) :
    coeff d (formalQSequence t F N α)=coeff d (formalQSequence t F n α) := by
  induction N, v using Nat.le_induction with
  | base => rfl
  | succ k hk IH =>
    exact (formal_q_sequence_adjacent t F k α d (by omega)).trans IH

def actualFormalCoupledLimit (t : σ) (F : CoupledQuasilinearSeries σ κ) :
    FormalVector σ κ := fun α d =>
      coeff d (formalQSequence t F (d t) α)

private theorem actual_formal_limit_initial_zero (t : σ)
    (F : CoupledQuasilinearSeries σ κ) : ZeroNormalSlice t (actualFormalCoupledLimit t F) := by
  intro α d D
  change coeff d (formalQSequence t F (d t) α)=0
  rw [D]
  simp [formalQSequence]

private theorem actual_formal_limit_agreement (t : σ) (F : CoupledQuasilinearSeries σ κ) (n : ℕ) :
    ∀ α, AgreeNormal t (n+1) (actualFormalCoupledLimit t F α) (formalQSequence t F n α) := by
  intro α d hd
  change coeff d (formalQSequence t F (d t) α)=coeff d (formalQSequence t F n α)
  exact (formal_q_sequence_stable t F α d le_rfl (by omega : d t≤n)).symm

theorem actual_coupled_formal_limit_fixes_picard
    (t : σ) (F : CoupledQuasilinearSeries σ κ) :
    formalQPicard t F (actualFormalCoupledLimit t F) = actualFormalCoupledLimit t F := by
  funext α
  ext d
  let n := d t
  have H := actual_quasilinear_formal_picard_advances_normal_agreement t F
    (actualFormalCoupledLimit t F) (formalQSequence t F n) (n+1)
    (actual_formal_limit_initial_zero t F) (formal_q_sequence_zero t F n)
    (actual_formal_limit_agreement t F n) α d (by dsimp [n]; omega)
  have K := actual_formal_limit_agreement t F (n+1) α d (by dsimp [n]; omega)
  exact H.trans K.symm

theorem actual_coupled_formal_normal_equation
    (t : σ) (F : CoupledQuasilinearSeries σ κ) :
    ∃ u : FormalVector σ κ, ZeroNormalSlice t u ∧ ∀ α, pderiv t (u α)=formalQRight t F u α := by
  refine ⟨actualFormalCoupledLimit t F,actual_formal_limit_initial_zero t F,fun α => ?_⟩
  let u := actualFormalCoupledLimit t F
  have H : timePrimitive t (formalQRight t F u α)=u α :=
    congrFun (actual_coupled_formal_limit_fixes_picard t F) α
  change pderiv t (u α) = _
  rw [← H, actual_formal_normal_primitive_right_inverse]

omit [Fintype σ] [DecidableEq σ] in
theorem CoeffMajorized.sum {α : Type*} (s : Finset α) (a b : α→MvPowerSeries σ ℝ)
    (H : ∀ i∈s, CoeffMajorized (a i) (b i)) :
    CoeffMajorized (∑ i∈s,a i) (∑ i∈s,b i) := by
  intro d
  simp only [map_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => H i hi d)

theorem actual_coupled_picard_majorized
    (t : σ) (F G : CoupledQuasilinearSeries σ κ) (u v : FormalVector σ κ)
    (U : ZeroNormalSlice t u) (V : ZeroNormalSlice t v)
    (sources : ∀ α, CoeffMajorized (F.source α) (G.source α))
    (coefficients : ∀ α i β, CoeffMajorized (F.coefficient α i β) (G.coefficient α i β))
    (H : ∀ α, CoeffMajorized (u α) (v α)) :
    ∀ α, CoeffMajorized (formalQPicard t F u α) (formalQPicard t G v α) := by
  have A : ∀ i, CoeffMajorized (ckArguments u i) (ckArguments v i) := by
    intro i
    cases i with
    | inl i =>
        intro e
        change |coeff e (X i : MvPowerSeries σ ℝ)|≤coeff e (X i : MvPowerSeries σ ℝ)
        simp only [coeff_X,apply_ite (abs : ℝ→ℝ),abs_one,abs_zero,le_rfl]
    | inr α => exact H α
  have step (f g : MvPowerSeries (σ⊕κ) ℝ) (B : CoeffMajorized f g) :
      CoeffMajorized (subst (ckArguments u) f) (subst (ckArguments v) g) :=
    B.subst A (formal_arguments_constant_zero t u U) (formal_arguments_constant_zero t v V)
  intro α
  unfold formalQPicard
  apply CoeffMajorized.timePrimitive
  unfold formalQRight
  apply (step _ _ (sources α)).add
  exact CoeffMajorized.sum _ _ _ fun i _ => CoeffMajorized.sum _ _ _ fun β _ =>
    (step _ _ (coefficients α i β)).mul ((H β).pderiv i)

theorem actual_coupled_formal_solution_is_majorized
    (t : σ) (F G : CoupledQuasilinearSeries σ κ) (v : FormalVector σ κ)
    (V : ZeroNormalSlice t v) (vpos : ∀ α d, 0≤coeff d (v α))
    (sources : ∀ α, CoeffMajorized (F.source α) (G.source α))
    (coefficients : ∀ α i β, CoeffMajorized (F.coefficient α i β) (G.coefficient α i β))
    (fixed : formalQPicard t G v=v) :
    ∀ α, CoeffMajorized (actualFormalCoupledLimit t F α) (v α) := by
  have step : ∀ n α, CoeffMajorized (formalQSequence t F n α) (v α) := by
    intro n
    induction n with
    | zero =>
        intro α d
        simpa [formalQSequence] using vpos α d
    | succ n I =>
        intro α
        have Q := actual_coupled_picard_majorized t F G (formalQSequence t F n) v
          (formal_q_sequence_zero t F n) V sources coefficients I α
        rwa [fixed] at Q
  intro α d
  exact step (d t) α d


end
end SAQG.Sections.Gravity.MaterialCK

#print axioms SAQG.Sections.Gravity.MaterialCK.actual_quasilinear_formal_picard_advances_normal_agreement
#print axioms SAQG.Sections.Gravity.MaterialCK.actual_coupled_formal_limit_fixes_picard
#print axioms SAQG.Sections.Gravity.MaterialCK.actual_coupled_formal_normal_equation

#print axioms SAQG.Sections.Gravity.MaterialCK.actual_coupled_picard_majorized
#print axioms SAQG.Sections.Gravity.MaterialCK.actual_coupled_formal_solution_is_majorized
