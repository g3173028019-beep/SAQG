import Gravity.MaterialNashClassicalGradeBridge
import Gravity.MaterialNashNewtonTuple
import Gravity.MaterialNashTorusGradeInterpolation
import Mathlib.Analysis.Complex.OperatorNorm

/-! A finite smooth jet law acts on genuine periodic channels. The
estimate has one high factor, so it can be used for actual rational
finite-jet coefficients, not merely to show each fixed C^k norm is finite. -/
noncomputable section
open Finset Function MeasureTheory UnitAddTorus
open scoped Topology BigOperators ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1550000

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "T" => Torus ι
local notation "X" => Plane ι
local notation "Z" => (J→ℝ)

def realJetReadout (u : TorusChannels ι J) (x : X) : Z :=
  fun i=> (torusLift (u i) x).re

def smoothPeriodicSuperposition (G : Z→ℂ) (cG : Continuous G) (u : TorusChannels ι J) : C(T,ℂ) where
  toFun x := G (fun j=> (u j x).re)
  continuous_toFun := cG.comp (continuous_pi (fun i=>Complex.continuous_re.comp (u i).continuous))

theorem original_superposition_is_actual_lift (G : Z→ℂ) (cG : Continuous G)
    (u : TorusChannels ι J) :
    torusLift (smoothPeriodicSuperposition G cG u)=G ∘ realJetReadout u := rfl

private def pickRe (i : J) : ℂ→L[ℝ]Z :=
  (ContinuousLinearMap.single ℝ (fun _ : J=>ℝ) i).comp Complex.reCLM

private theorem pickRe_norm (i : J) : ‖pickRe i‖≤1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [Complex.reCLM_norm,mul_one]
  exact ContinuousLinearMap.norm_single_le_one ℝ (fun _ : J=>ℝ) i

private theorem realJetReadout_expansion (u : TorusChannels ι J) :
    realJetReadout u=∑ i : J, (pickRe i : ℂ→Z) ∘ torusLift (u i) := by
  funext x j
  change (torusLift (u j) x).re =
    (∑ i : J, (pickRe i : ℂ→Z) ∘ torusLift (u i)) x j
  simp only [Finset.sum_apply,Function.comp_apply,pickRe,ContinuousLinearMap.comp_apply]
  have E (i : J) : (ContinuousLinearMap.single ℝ (fun _ : J=>ℝ) i)
      (Complex.reCLM (torusLift (u i) x)) j =
      if i=j then (torusLift (u i) x).re else 0 := by
    by_cases H : i=j
    · subst i
      simp [ContinuousLinearMap.single]
    · simp [ContinuousLinearMap.single,H]
  simp only [E,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem original_real_jet_readout_smooth (u : TorusChannels ι J) (U : channelsRapid u) :
    ContDiff ℝ ∞ (realJetReadout u) := by
  let h : J→X→Z := fun i=>pickRe i ∘ torusLift (u i)
  rw [realJetReadout_expansion]
  change ContDiff ℝ ∞ (∑ i,h i)
  have E : (∑ i,h i) = fun x => ∑ i,h i x := by funext x; rw [Finset.sum_apply]
  rw [E]
  exact ContDiff.sum (s:=Finset.univ) (fun i _ =>
    (pickRe i).contDiff.comp (actual_torus_rapid_classically_smooth (u i) (U i)).1)

theorem original_real_jet_high_derivative (u : TorusChannels ι J) (U : channelsRapid u)
    (j : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ j (realJetReadout u) x‖ ≤ (2*Real.pi)^j*channelGrade 0 j u := by
  let h : J→X→Z := fun i=>pickRe i ∘ torusLift (u i)
  have Hj (i : J) : ContDiff ℝ j (h i) :=
    ((pickRe i).contDiff.comp (actual_torus_rapid_classically_smooth (u i) (U i)).1).of_le (by simp)
  have P (i : J) : ‖iteratedFDeriv ℝ j (h i) x‖ ≤ (2*Real.pi)^j*torusGrade j (u i) := by
    have N := (pickRe i).norm_iteratedFDeriv_comp_left
      (actual_torus_rapid_classically_smooth (u i) (U i)).1.contDiffAt (n:=j) (x:=x) (by simp)
    refine N.trans ?_
    apply (mul_le_mul_of_nonneg_right (pickRe_norm i) (norm_nonneg _)).trans
    rw [one_mul]
    exact (actual_torus_rapid_classically_smooth (u i) (U i)).2 j x
  rw [realJetReadout_expansion,iteratedFDeriv_sum_apply (fun i _ => (Hj i).contDiffAt)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _=>P i).trans_eq ?_)
  simp only [← Finset.mul_sum,channelGrade,Nat.zero_add]

def jetBudget (u : TorusChannels ι J) (j : ℕ) : ℝ := 1+channelGrade 0 j u

theorem jet_budget_one_le (u : TorusChannels ι J) (j : ℕ) : 1≤jetBudget u j :=
  le_add_of_nonneg_right (original_channel_grade_nonneg _ _ _)

private theorem jet_budget_split (u : TorusChannels ι J) (U : channelsRapid u)
    (j m : ℕ) (Jm : j≤m) (L : ℝ) (L₁ : 1≤L) :
    jetBudget u (1+j)≤L^j*jetBudget u 1+(L^j/L^m)*jetBudget u (1+m) := by
  have G := Finset.sum_le_sum (s:=(Finset.univ : Finset J)) (fun i _=>
    actual_torus_grade_frequency_split (u i) (U i) 1 j m Jm L L₁)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at G
  have P : 1≤L^j := one_le_pow₀ L₁
  have Q : 0≤L^j/L^m := by positivity
  unfold jetBudget channelGrade
  simp only [Nat.zero_add,mul_add,mul_one]
  linarith

theorem original_actual_superposition_high_spatial (u : TorusChannels ι J) (U : channelsRapid u)
    (G : Z→ℂ) (HG : ContDiff ℝ ∞ G) (m : ℕ) (m₀ : 0<m) (A : ℝ) (A₀ : 0≤A)
    (Outer : ∀ j≤m,∀ x,‖iteratedFDeriv ℝ j G (realJetReadout u x)‖≤A)
    (x : X) :
    ‖iteratedFDeriv ℝ m (G ∘ realJetReadout u) x‖≤
      (Fintype.card (OrderedFinpartition m):ℝ)*A*(2*jetBudget u 1)^m*
        (2*Real.pi)^(m+m)*jetBudget u (m+1) := by
  let B := jetBudget u 1
  let H := jetBudget u (m+1)
  let Q : ℝ := 2*Real.pi
  have B₁ : 1≤B := jet_budget_one_le _ _
  have H₁ : 1≤H := jet_budget_one_le _ _
  have Q₁ : 1≤Q := by unfold Q; linarith [Real.pi_gt_three]
  obtain ⟨L,L₁,Eq,_,Hi⟩ := actual_common_tame_frequency_scale 1 1 B H one_pos
    (zero_lt_one.trans_le B₁) m m₀
  have L₀ : 0<L := zero_lt_one.trans_le L₁
  have W (s : ℕ) (S : 1≤s) (Sm : s≤m) : jetBudget u s≤2*B*L^(s-1) := by
    have C : 1+(s-1)=s := by omega
    have R := jet_budget_split u U (s-1) m (by omega) L L₁
    rw [C,add_comm 1 m] at R
    refine R.trans ?_
    calc
      _ ≤ L^(s-1)*B+(L^(s-1)/L^m)*(L^m*B) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left Hi (by positivity))
      _ = _ := by field_simp [L₀.ne']; ring
  have Ij (j : ℕ) (J₁ : 1≤j) (Jm : j≤m) :
      ‖iteratedFDeriv ℝ j (realJetReadout u) x‖≤(2*B)*Q^j*L^(j-1) := by
    have P : channelGrade 0 j u≤jetBudget u j := le_add_of_nonneg_left zero_le_one
    calc
      _ ≤ Q^j*channelGrade 0 j u := original_real_jet_high_derivative u U j x
      _ ≤ Q^j*(2*B*L^(j-1)) :=
        mul_le_mul_of_nonneg_left (P.trans (W j J₁ Jm)) (by positivity)
      _ = _ := by ring
  have Oj (j : ℕ) (Jm : j≤m) :
      ‖iteratedFDeriv ℝ j G (realJetReadout u x)‖≤A*Q^j*L^j := by
    exact (Outer j Jm x).trans (by
      rw [mul_assoc]
      exact le_mul_of_one_le_right A₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ Q₁) (one_le_pow₀ L₁)))
  have R := actual_balanced_faa_di_bruno (realJetReadout u) G (original_real_jet_readout_smooth u U)
    HG m x A (2*B) Q L A₀ (by linarith) Q₁ L₁ Oj Ij
  apply R.trans
  have R₀ : L^m≤H := by
    rw [Eq]
    simp only [div_one]
    apply max_le H₁
    apply max_le H₁
    apply (div_le_iff₀ (zero_lt_one.trans_le B₁)).2
    exact le_mul_of_one_le_right (zero_le_one.trans H₁) B₁
  exact mul_le_mul_of_nonneg_left R₀ (by positivity)

theorem original_actual_superposition_high_fourier {d : ℕ}
    (u : TorusChannels (Fin (d+1)) J) (U : channelsRapid u)
    (G : Z→ℂ) (HG : ContDiff ℝ ∞ G) (k : ℕ) (A : ℝ) (A₀ : 0≤A)
    (Outer : ∀ j≤k+2*(d+1),∀ x,‖iteratedFDeriv ℝ j G (realJetReadout u x)‖≤A) :
    let m := k+2*(d+1)
    let V := (Fintype.card (OrderedFinpartition m):ℝ)*A*(2*jetBudget u 1)^m*(2*Real.pi)^(m+m)
    torusGrade k (smoothPeriodicSuperposition G HG.continuous u)≤
      (classicalToFourierConstant d k*(A+V))*jetBudget u (m+1) := by
  intro m V
  let f := smoothPeriodicSuperposition G HG.continuous u
  have F : ContDiff ℝ ∞ (torusLift f) := by
    rw [show torusLift f=G ∘ realJetReadout u from rfl]
    exact HG.comp (original_real_jet_readout_smooth u U)
  have A' : 1≤jetBudget u (m+1) := jet_budget_one_le _ _
  have B₀ : 0≤jetBudget u 1 := zero_le_one.trans (jet_budget_one_le _ _)
  have V₀ : 0≤V := by unfold V; positivity
  have R (x : Plane (Fin (d+1))) : ‖torusLift f x‖≤(A+V)*jetBudget u (m+1) := by
    have L := Outer 0 (Nat.zero_le _) x
    rw [norm_iteratedFDeriv_zero] at L
    exact L.trans ((le_add_of_nonneg_right V₀).trans
      (le_mul_of_one_le_right (add_nonneg A₀ V₀) A'))
  have D (x : Plane (Fin (d+1))) :
      ‖iteratedFDeriv ℝ m (torusLift f) x‖≤(A+V)*jetBudget u (m+1) := by
    have H : 0<m := by unfold m; omega
    have Q := original_actual_superposition_high_spatial u U G HG m H A A₀ Outer x
    exact Q.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left A₀)
      (zero_le_one.trans A'))
  exact (actual_classical_grade_bounded_by_iterated_jets f F k _ R D).trans_eq (by ring)

#print axioms original_superposition_is_actual_lift
#print axioms original_real_jet_high_derivative
#print axioms original_actual_superposition_high_spatial
#print axioms original_actual_superposition_high_fourier
end SAQG.Sections.Gravity.MaterialNash
