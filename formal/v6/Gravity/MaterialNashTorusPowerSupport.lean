import Gravity.MaterialNashTorusTameProduct
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-! Finite product of absolutely summable families and the uniform
finite Jensen estimate used for polynomial rather than exponential
growth of the high grade under repeated multiplication. -/
noncomputable section
open Finset Function
open scoped BigOperators Topology
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 950000

theorem nash_finite_product_sums {α A : Type*} [NormedCommRing A] [CompleteSpace A]
    (m : ℕ) (f : Fin m→α→A) (S : ∀ j, Summable (fun a=>‖f j a‖)) :
    Summable (fun p : Fin m→α=>‖∏ j, f j (p j)‖) ∧
      (∑' p : Fin m→α, ∏ j, f j (p j)) = ∏ j, ∑' a, f j a := by
  induction m with
  | zero =>
    let u : Fin 0→α := fun i => Fin.elim0 i
    have F : ∀ p : Fin 0→α, p=u := fun p=> Subsingleton.elim _ _
    refine ⟨?_,?_⟩
    · have H : (fun p : Fin 0→α => ‖∏ j, f j (p j)‖) =
          fun p => if p=u then ‖(1:A)‖ else 0 := by
        funext p; rw [ite_eq_left (F p)]; simp
      rw [H]
      exact (hasSum_ite_eq u _).summable
    · rw [tsum_eq_single u]
      · simp
      · intro p h
        exact (h (F p)).elim
  | succ m ih =>
    let g : Fin m→α→A := fun j => f j.succ
    obtain ⟨P,E⟩ := ih g (fun j=>S j.succ)
    let e : α × (Fin m→α) ≃ (Fin (m+1)→α) := Fin.consEquiv (fun _=>α)
    let U : α × (Fin m→α)→A := fun p => f 0 p.1 * ∏ j : Fin m, g j (p.2 j)
    have K (p : α × (Fin m→α)) :
        (∏ j : Fin (m+1), f j (e p j)) = U p := by
      rw [Fin.prod_univ_succ]
      rfl
    refine ⟨?_,?_⟩
    · apply e.summable_iff.1
      change Summable (fun p : α × (Fin m→α)=>‖∏ j : Fin (m+1), f j (e p j)‖)
      simp_rw [K]
      exact (S 0).mul_norm P
    · calc
        _ = ∑' p : α × (Fin m→α), ∏ j : Fin (m+1), f j (e p j) := by
          exact (e.tsum_eq (fun p : Fin (m+1)→α=>∏ j : Fin (m+1), f j (p j))).symm
        _ = ∑' p,U p := tsum_congr K
        _ = (∑' a,f 0 a)*(∑' p : Fin m→α, ∏ j : Fin m,g j (p j)) :=
          (tsum_mul_tsum_of_summable_norm (S 0) P).symm
        _ = _ := by rw [E,Fin.prod_univ_succ]

theorem nash_real_finite_product_sums {α : Type*} (m : ℕ) (f : Fin m→α→ℝ)
    (F : ∀ j a,0≤f j a) (S : ∀ j, Summable (f j)) :
    Summable (fun p : Fin m→α=>∏ j, f j (p j)) ∧
      (∑' p : Fin m→α, ∏ j, f j (p j)) = ∏ j,∑' a, f j a := by
  have R := nash_finite_product_sums m f (fun j=>by
    simp only [Real.norm_of_nonneg (F j _)]; exact S j)
  exact ⟨by simpa only [Real.norm_of_nonneg (Finset.prod_nonneg fun j _=>F j _)] using R.1,R.2⟩

theorem nash_weighted_finite_jensen (m k : ℕ) (hm : 0<m) (a : Fin m→ℝ)
    (A : ∀ j,0≤a j) :
    (∑ j, a j)^k≤ (m:ℝ)^k * ((m:ℝ)⁻¹ * ∑ j, (a j)^k) := by
  have M : (0:ℝ)<m := by exact_mod_cast hm
  have J := (convexOn_pow (𝕜:=ℝ) k).map_sum_le
    (t:=(Finset.univ : Finset (Fin m))) (w:=fun _=>(m:ℝ)⁻¹) (p:=a)
    (fun _ _ => (inv_pos.2 M).le)
    (by rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,mul_inv_cancel₀ M.ne'])
    (fun j _=>A j)
  simp only [smul_eq_mul,← Finset.mul_sum,mul_pow] at J
  have Q := mul_le_mul_of_nonneg_left J (pow_nonneg M.le k)
  rwa [← mul_assoc,← mul_pow,mul_inv_cancel₀ M.ne',one_pow,one_mul] at Q

end SAQG.Sections.Gravity.MaterialNash

#print axioms SAQG.Sections.Gravity.MaterialNash.nash_finite_product_sums
#print axioms SAQG.Sections.Gravity.MaterialNash.nash_real_finite_product_sums
#print axioms SAQG.Sections.Gravity.MaterialNash.nash_weighted_finite_jensen
