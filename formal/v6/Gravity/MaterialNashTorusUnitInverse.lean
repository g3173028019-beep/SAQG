import Gravity.MaterialNashTorusTamePower
import Mathlib.Analysis.SpecificLimits.Normed

/-! Exact geometric inverse near the constant one. The polynomial tame
power bounds control the same actual absolutely convergent periodic
function in every grade, not just its Banach sup norm. -/
noncomputable section
open Finset Function UnitAddTorus
open scoped BigOperators Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "T" => Torus ι
local notation "W" => Wave ι

def nashInverseConstant (k : ℕ) (ρ : ℝ) : ℝ :=
  ∑' j : ℕ, ((j+1:ℕ):ℝ)^k * ρ^j

theorem nashInverseConstant_summable (k : ℕ) {ρ : ℝ} (ρ0 : 0≤ρ) (ρ1 : ρ<1) :
    Summable (fun j : ℕ=>((j+1:ℕ):ℝ)^k * ρ^j) := by
  have S : Summable (fun j : ℕ=>(j:ℝ)^k*ρ^j) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg ρ0])
  have P := (summable_nat_add_iff 1).2 S
  by_cases Z : ρ=0
  · subst ρ
    have E (j : ℕ) : ((j+1:ℕ):ℝ)^k * (0:ℝ)^j = if j=0 then 1 else 0 := by
      by_cases H : j=0
      · subst j; simp
      · rw [zero_pow H,ite_eq_right H,mul_zero]
    simp_rw [E]
    exact (hasSum_ite_eq 0 _).summable
  · have E (j : ℕ) : ((j+1:ℕ):ℝ)^k*ρ^j =
          ((j+1:ℕ):ℝ)^k*ρ^(j+1)*ρ⁻¹ := by rw [pow_succ,mul_assoc,mul_assoc,mul_inv_cancel₀ Z,mul_one]
    simp_rw [E]
    exact P.mul_right _

private theorem grade_neg (k : ℕ) (u : C(T,ℂ)) :
    torusGradeTerm k (-u)=torusGradeTerm k u := by
  funext n
  simp [torusGradeTerm]

theorem actual_torus_sup_le_grade_zero (f : C(T,ℂ)) (F : TorusRapid f) :
    ‖f‖≤torusGrade 0 f := by
  have S := F 0
  have P : Summable (fun n : W=>‖coeffLin n f‖) := by
    change Summable (fun n : W=>torusGradeTerm 0 f n) at S
    simpa only [torusGradeTerm,pow_zero,one_mul] using S
  have H := (hasSum_mFourier_series_of_summable (f:=f) P.of_norm).tsum_eq
  have M (n : W) : ‖coeffLin n f • mFourier n‖=‖coeffLin n f‖ := by
    rw [norm_smul,mFourier_norm,mul_one]
  have Q : Summable (fun n : W=>‖coeffLin n f • mFourier n‖) := by simpa only [M] using P
  calc
    ‖f‖ = ‖∑' n : W, coeffLin n f • mFourier n‖ := congrArg norm H.symm
    _ ≤ ∑' n : W, ‖coeffLin n f • mFourier n‖ := norm_tsum_le_tsum_norm Q
    _ = torusGrade 0 f := tsum_congr (fun n=>by rw [M,torusGradeTerm,pow_zero,one_mul])

def actualNeumannTail (u : C(T,ℂ)) : C(T,ℂ) := ∑' j : ℕ, (-u)^(j+1)

private theorem actual_neumann_term_grade (u : C(T,ℂ)) (U : TorusRapid u)
    {ρ : ℝ} (_ρ0 : 0≤ρ) (B : torusGrade 0 u≤ρ) (k j : ℕ) :
    Summable (torusGradeTerm k ((-u)^(j+1))) ∧
    torusGrade k ((-u)^(j+1))≤(((j+1:ℕ):ℝ)^k * ρ^j)*torusGrade k u := by
  have V : TorusRapid (-u) := fun r => by rw [grade_neg]; exact U r
  have E (r : ℕ) : torusGrade r (-u)=torusGrade r u := by unfold torusGrade; rw [grade_neg]
  have H := actual_torus_tame_power (j+1) k (Nat.succ_pos _) (-u) V
  rw [E,E,Nat.add_sub_cancel] at H
  refine ⟨H.1,H.2.trans ?_⟩
  have N (r : ℕ) : 0≤torusGrade r u := tsum_nonneg (torusGradeTerm_nonneg _ _)
  have Z := pow_le_pow_left₀ (N 0) B j
  calc
    _ ≤ ((j+1:ℕ):ℝ)^k * torusGrade k u * ρ^j :=
      mul_le_mul_of_nonneg_left Z (mul_nonneg (by positivity) (N k))
    _ = _ := by ring

private theorem actual_neumann_coeff_matrix (u : C(T,ℂ)) (U : TorusRapid u)
    {ρ : ℝ} (ρ0 : 0≤ρ) (ρ1 : ρ<1) (B : torusGrade 0 u≤ρ) (k : ℕ) :
    let P := fun p : ℕ×W=>waveWeight p.2^k*‖coeffLin p.2 ((-u)^(p.1+1))‖
    Summable P ∧ (∑' p,P p)≤nashInverseConstant k ρ * torusGrade k u := by
  let P := fun p : ℕ×W=>torusGradeTerm k ((-u)^(p.1+1)) p.2
  have C (j : ℕ) := actual_neumann_term_grade u U ρ0 B k j
  have D := Summable.of_nonneg_of_le
    (fun j => tsum_nonneg (torusGradeTerm_nonneg k ((-u)^(j+1)))) (fun j=>(C j).2)
    ((nashInverseConstant_summable k ρ0 ρ1).mul_right (torusGrade k u))
  have S : Summable P := (summable_prod_of_nonneg (fun p=>torusGradeTerm_nonneg k _ p.2)).2
    ⟨fun j => (C j).1,D⟩
  change Summable P ∧ (∑' p,P p)≤_
  refine ⟨S,?_⟩
  rw [S.tsum_prod,nashInverseConstant,← tsum_mul_right]
  exact D.tsum_le_tsum (fun j=>(C j).2) ((nashInverseConstant_summable k ρ0 ρ1).mul_right _)

theorem actual_neumann_tail_tame (u : C(T,ℂ)) (U : TorusRapid u)
    {ρ : ℝ} (ρ0 : 0≤ρ) (ρ1 : ρ<1) (B : torusGrade 0 u≤ρ) :
    TorusRapid (actualNeumannTail u) ∧
      ∀ k,torusGrade k (actualNeumannTail u)≤nashInverseConstant k ρ * torusGrade k u := by
  let a := fun p : ℕ×W=>coeffLin p.2 ((-u)^(p.1+1))
  let l := fun p : ℕ×W=>p.2
  have S := (actual_neumann_coeff_matrix u U ρ0 ρ1 B 0).1
  have H : Summable (fun p : ℕ×W=>‖a p • mFourier (l p)‖) := by
    simpa only [a,l,norm_smul,mFourier_norm,mul_one,pow_zero,one_mul] using S
  have J (j : ℕ) : (∑' n : W, a (j,n) • mFourier n)=(-u)^(j+1) := by
    have D := (actual_neumann_term_grade u U ρ0 B 0 j).1
    change Summable (fun n : W=>torusGradeTerm 0 ((-u)^(j+1)) n) at D
    have Q : Summable (fun n : W=>‖a (j,n)‖) := by
      simpa only [a,torusGradeTerm,pow_zero,one_mul] using D
    exact (hasSum_mFourier_series_of_summable (f:=(-u)^(j+1)) Q.of_norm).tsum_eq
  have E : (∑' p : ℕ×W,a p • mFourier (l p))=actualNeumannTail u := by
    rw [H.of_norm.tsum_prod]
    exact tsum_congr J
  have P (k : ℕ) := actual_neumann_coeff_matrix u U ρ0 ρ1 B k
  have G (k : ℕ) := actual_torus_grade_of_labelled_modes (actualNeumannTail u) k a l E (P k).1
  exact ⟨fun k=>(G k).1,fun k=>(G k).2.trans (P k).2⟩

theorem actual_neumann_inverse_readback (u : C(T,ℂ)) (U : TorusRapid u)
    {ρ : ℝ} (ρ1 : ρ<1) (B : torusGrade 0 u≤ρ) (x : T) :
    (1+u x)≠0 ∧ (1+actualNeumannTail u) x=(1+u x)⁻¹ := by
  have K : ‖u‖<1 := ((actual_torus_sup_le_grade_zero u U).trans B).trans_lt ρ1
  have Kx : ‖u x‖<1 := (u.norm_coe_le_norm x).trans_lt K
  have Kneg : ‖(-u:C(T,ℂ))‖<1 := by rwa [norm_neg]
  have Q : (1+u x)≠0 := by
    intro e
    have Y : u x=(-1:ℂ) := by linear_combination e
    rw [Y,norm_neg,norm_one] at Kx
    exact (lt_irrefl _ Kx)
  have S := (summable_nat_add_iff 1).2 (summable_geometric_of_norm_lt_one Kneg)
  have J := (ContinuousMap.evalCLM ℂ x).map_tsum S
  change actualNeumannTail u x=(∑' j : ℕ, (-u x)^(j+1)) at J
  refine ⟨Q,?_⟩
  change 1 + actualNeumannTail u x = _
  rw [J]
  simp_rw [pow_succ']
  rw [tsum_mul_left,tsum_geometric_of_norm_lt_one (ξ:=(-u x)) (by rwa [norm_neg]),sub_neg_eq_add]
  field_simp [Q]
  ring

end SAQG.Sections.Gravity.MaterialNash

#print axioms SAQG.Sections.Gravity.MaterialNash.nashInverseConstant_summable
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_sup_le_grade_zero
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_neumann_tail_tame
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_neumann_inverse_readback
