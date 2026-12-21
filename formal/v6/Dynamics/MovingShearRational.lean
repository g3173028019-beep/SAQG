import Dynamics.MovingShearCentred
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

/-! §30.2: exact finite rational tomography, degree count, and uniqueness
from 2n−2 distinct interior *inverted* samples. -/
namespace SAQG.Full.Dynamics.MovingShearRational
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.MovingShearCentred Finset Polynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 850000

variable {ι : Type*} [DecidableEq ι]

def den (D : Finset ι) (g : ι → ℝ) : ℝ[X] :=
  ∏ j ∈ D, (C (g j)-X)

def num (D : Finset ι) (g q : ι → ℝ) : ℝ[X] :=
  ∑ i ∈ D, C (q i)*den (D.erase i) g

theorem rational_den_bound (D : Finset ι) (g : ι → ℝ) : (den D g).natDegree ≤ D.card := by
  unfold den
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ D, (1:ℕ) := Finset.sum_le_sum fun i _ =>
      (natDegree_sub_le _ _).trans (by simp)
    _ = D.card := by simp

theorem rational_num_bound (D : Finset ι) (g q : ι → ℝ) :
    (num D g q).natDegree ≤ D.card-1 := by
  unfold num
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have h := rational_den_bound (D.erase i) g
  rw [Finset.card_erase_of_mem hi] at h
  exact (natDegree_mul_le (p := C (q i)) (q := den (D.erase i) g)).trans (by simpa using h)

theorem finite_rational_identity (D : Finset ι) (g q : ι → ℝ) (t : ℝ)
    (ht : ∀ i ∈ D, t ≠ g i) :
    (∑ i ∈ D, q i/(g i-t)) = (num D g q).eval t/(den D g).eval t := by
  have he (E : Finset ι) : (den E g).eval t=∏ i ∈ E, (g i-t) := by
    simp [den,Polynomial.eval_prod]
  have hn : (den D g).eval t≠0 := by
    rw [he]
    exact Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.mpr (ht i hi).symm
  apply (eq_div_iff hn).2
  simp only [num,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [he,he,← Finset.prod_erase_mul D _ hi]
  have H := sub_ne_zero.mpr (ht i hi).symm
  field_simp [H]

/-- Full degrees and exact evaluation of the true higher-channel
projector return at the original selected intercept, not an arbitrary
rational function fitted to unprocessed rate points. -/
theorem original_tomography_rational_degrees [Fintype ι] [Nonempty ι]
    (S : SpectralPort ι) (x : ℝ) (hx : 0 ≤ x) :
    let D := Finset.univ.erase (firstIndex S x hx)
    let g := fun i => (loadedPort S x hx).mass i-lowest S x
    let q := (loadedPort S x hx).p
    (num D g q).natDegree ≤ Fintype.card ι-2 ∧
    (den D g).natDegree ≤ Fintype.card ι-1 ∧
    ∀ t : ℝ, (∀ i ∈ D, t≠g i) →
      higherReturn S x hx t = (num D g q).eval t/(den D g).eval t := by
  intro D g q
  have hD : D.card=Fintype.card ι-1 := by
    unfold D
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  have hN := rational_num_bound D g q
  rw [hD] at hN
  refine ⟨by omega,by simpa only [hD] using rational_den_bound D g,?_⟩
  intro t ht
  exact finite_rational_identity D g q t ht

theorem original_tomography_inverted_samples_unique (n : ℕ) (hn : 2 ≤ n)
    (N₁ D₁ N₂ D₂ : ℝ[X])
    (hN₁ : N₁.natDegree ≤ n-2) (hN₂ : N₂.natDegree ≤ n-2)
    (hD₁ : D₁.natDegree ≤ n-1) (hD₂ : D₂.natDegree ≤ n-1)
    (E : Finset ℝ) (hE : 2*n-2 ≤ E.card)
    (hdata : ∀ t ∈ E, D₁.eval t≠0 ∧ D₂.eval t≠0 ∧
      N₁.eval t/D₁.eval t=N₂.eval t/D₂.eval t) :
    N₁*D₂=N₂*D₁ ∧ ∀ t : ℝ, D₁.eval t≠0 → D₂.eval t≠0 →
      N₁.eval t/D₁.eval t=N₂.eval t/D₂.eval t := by
  let P := N₁*D₂-N₂*D₁
  have hDeg : P.natDegree ≤ 2*n-3 := by
    have h1 := (natDegree_mul_le (p := N₁) (q := D₂)).trans (Nat.add_le_add hN₁ hD₂)
    have h2 := (natDegree_mul_le (p := N₂) (q := D₁)).trans (Nat.add_le_add hN₂ hD₁)
    exact (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
  have hEval (t : ℝ) (ht : t ∈ E) : P.eval t=0 := by
    obtain ⟨h1,h2,hd⟩ := hdata t ht
    have hd' := (div_eq_div_iff h1 h2).mp hd
    simp [P,hd']
  have hZero : P=0 := by
    by_contra hP
    have hmem : E ⊆ P.roots.toFinset := by
      intro t ht
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).2 (hEval t ht))
    have hCard := (Finset.card_le_card hmem).trans (Multiset.toFinset_card_le P.roots)
    have hFinal := hCard.trans ((Polynomial.card_roots' P).trans hDeg)
    omega
  have hEq : N₁*D₂=N₂*D₁ := sub_eq_zero.mp hZero
  refine ⟨hEq,?_⟩
  intro t h1 h2
  apply (div_eq_div_iff h1 h2).2
  simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval t) hEq

#print axioms original_tomography_rational_degrees
#print axioms original_tomography_inverted_samples_unique
end
end SAQG.Full.Dynamics.MovingShearRational
