import Gravity.MaterialNashTorusTameChain
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Sharp enough Fourier-grade interpolation via an explicitly chosen
frequency split. The common scale is chosen from both high/low ratios
so the true chain formula uses only one accumulated high exponent. -/
noncomputable section
open Finset UnitAddTorus
open scoped BigOperators Topology
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false

private theorem weight_splitting {w L : ℝ} (w0 : 0≤w) (L1 : 1≤L)
    (b j k : ℕ) (J : j≤k) :
    w^(b+j)≤L^j*w^b + (L^j/L^k)*w^(b+k) := by
  have L0 : 0<L := zero_lt_one.trans_le L1
  rcases le_total w L with Z|Z
  · have P := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w0 Z j) (pow_nonneg w0 b)
    rw [← pow_add] at P
    exact (P.trans_eq (mul_comm _ _)).trans (le_add_of_nonneg_right (by positivity))
  · apply le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos L0 _)).2
    have J' : j+(k-j)=k := Nat.add_sub_of_le J
    calc
      _ = (w^(b+j)*L^j)*L^(k-j) := by
        rw [show L^k=L^j*L^(k-j) by rw [←pow_add,J'],mul_assoc]
      _ ≤ (w^(b+j)*L^j)*w^(k-j) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ L0.le Z _) (by positivity)
      _ = _ := by
        rw [show w^(b+k)=w^(b+j)*w^(k-j) by rw [← pow_add, Nat.add_assoc, J']]
        ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "T" => Torus ι
local notation "W" => Wave ι

theorem actual_torus_grade_frequency_split (f : C(T,ℂ)) (R : TorusRapid f)
    (b j k : ℕ) (J : j≤k) (L : ℝ) (L1 : 1≤L) :
    torusGrade (b+j) f≤L^j*torusGrade b f+(L^j/L^k)*torusGrade (b+k) f := by
  unfold torusGrade
  rw [← tsum_mul_left,← tsum_mul_left,
    ← ((R b).mul_left (L^j)).tsum_add ((R (b+k)).mul_left (L^j/L^k))]
  apply (R (b+j)).tsum_le_tsum _
    (((R b).mul_left (L^j)).add ((R (b+k)).mul_left (L^j/L^k)))
  intro n
  have H := weight_splitting (waveWeight_pos n).le L1 b j k J
  have K := mul_le_mul_of_nonneg_right H (norm_nonneg (coeffLin n f))
  simpa only [torusGradeTerm,add_mul,mul_assoc] using K

def torusScalarBudget (f : C(T,ℂ)) (j : ℕ) : ℝ :=
  1+torusGrade j f

def torusVectorBudget (u : ι→C(T,ℂ)) (j : ℕ) : ℝ :=
  1+∑ i, torusGrade j (u i)

theorem torusScalarBudget_ge_one (f : C(T,ℂ)) (j : ℕ) : 1≤torusScalarBudget f j :=
  le_add_of_nonneg_right (tsum_nonneg (torusGradeTerm_nonneg _ _))

theorem torusVectorBudget_ge_one (u : ι→C(T,ℂ)) (j : ℕ) : 1≤torusVectorBudget u j :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>tsum_nonneg (torusGradeTerm_nonneg _ _))

theorem actual_torus_scalar_budget_split (f : C(T,ℂ)) (R : TorusRapid f)
    (j k : ℕ) (J : j≤k) (L : ℝ) (L1 : 1≤L) :
    torusScalarBudget f j ≤ L^j*torusScalarBudget f 0+(L^j/L^k)*torusScalarBudget f k := by
  have H := actual_torus_grade_frequency_split f R 0 j k J L L1
  simp only [zero_add] at H
  have L0 : 0<L := zero_lt_one.trans_le L1
  have P : 1≤L^j := one_le_pow₀ L1
  have Q : 0≤L^j/L^k := by positivity
  unfold torusScalarBudget
  simp only [mul_add,mul_one]
  linarith

theorem actual_torus_vector_budget_split (u : ι→C(T,ℂ))
    (U : ∀ i,TorusRapid (u i)) (j k : ℕ) (J : j≤k) (L : ℝ) (L1 : 1≤L) :
    torusVectorBudget u (1+j) ≤ L^j*torusVectorBudget u 1+
      (L^j/L^k)*torusVectorBudget u (1+k) := by
  have H := Finset.sum_le_sum (s:=(Finset.univ : Finset ι)) (fun i _=>
    actual_torus_grade_frequency_split (u i) (U i) 1 j k J L L1)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at H
  have L0 : 0<L := zero_lt_one.trans_le L1
  have P : 1≤L^j := one_le_pow₀ L1
  have Q : 0≤L^j/L^k := by positivity
  unfold torusVectorBudget
  simp only [mul_add,mul_one]
  linarith

theorem actual_common_tame_frequency_scale
    (A0 A1 B0 B1 : ℝ) (A : 0<A0) (B : 0<B0) (k : ℕ) (K : 0<k) :
    ∃ L : ℝ,1≤L ∧ L^k=max 1 (max (A1/A0) (B1/B0)) ∧
      A1≤L^k*A0 ∧ B1≤L^k*B0 := by
  let R := max (1:ℝ) (max (A1/A0) (B1/B0))
  have R1 : 1≤R := le_max_left _ _
  let L : ℝ := R^((k:ℝ)⁻¹)
  have L1 : 1≤L := Real.one_le_rpow R1 (inv_nonneg.2 (Nat.cast_nonneg _))
  have E : L^k=R := Real.rpow_inv_natCast_pow (zero_le_one.trans R1) K.ne'
  refine ⟨L,L1,E,?_,?_⟩
  · rw [E,← div_le_iff₀ A]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [E,← div_le_iff₀ B]
    exact (le_max_right _ _).trans (le_max_right _ _)

end SAQG.Sections.Gravity.MaterialNash

#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_grade_frequency_split
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_scalar_budget_split
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_vector_budget_split
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_common_tame_frequency_scale
