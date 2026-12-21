import Dynamics.DoubleArmFiniteTwoTrial
import Dynamics.DoubleArmFiniteSqueezeGram
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite two-mode min–max lower bridge. All projection, tail and
creation hypotheses are stated as exact finite relations so the
theorem does not presume an infinite-domain closure. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1300000

private theorem state_cauchy_squared (u v : State N) :
    (u⬝ᵥv)^2 ≤ normSq u*normSq v := by
  unfold normSq dotProduct
  simpa only [pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

theorem finite_first_level_lower_of_prefix_creation
    {W U : Type*} [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]
    [AddCommGroup U] [Module ℝ U]
    (H b : RealLoad N) (E₀ E₁ Elow Δ ℓ m : ℝ) (u₀ u₁ : State N)
    (encode : W→ₗ[ℝ] State N) (cut : State N→ₗ[ℝ] W)
    (prep : U→ₗ[ℝ] State N) (create : U→ₗ[ℝ] W)
    (hE : E₀ ≤ E₁) (hΔ : 0 ≤ Δ) (hℓ : 0 ≤ ℓ) (hm : 0 < m)
    (h₀ : normSq u₀=1) (h₁ : normSq u₁=1) (hOrth : u₀⬝ᵥu₁=0)
    (hEig₀ : H *ᵥ u₀=E₀ • u₀) (hEig₁ : H *ᵥ u₁=E₁ • u₁)
    (hRank : Module.finrank ℝ W ≤ Module.finrank ℝ (LinearMap.range create)+1)
    (hCreate : ∀ z,encode (create z)=bᵀ *ᵥ prep z)
    (hCoer : ∀ z,ℓ*normSq (prep z) ≤ normSq (encode (create z)))
    (hProjection : ∀ v : State N,v⬝ᵥencode (cut v)=normSq (encode (cut v)))
    (hTail : ∀ v : State N,normSq v=1 → energy H v ≤ E₁ →
      m ≤ normSq (encode (cut v)))
    (hLow : ∀ v : State N,normSq v=1 → Elow+Δ*normSq (b *ᵥ v) ≤ energy H v) :
    Elow+Δ*ℓ*m ≤ E₁ := by
  have hOrth' : u₁⬝ᵥu₀=0 := by rw [dotProduct_comm,hOrth]
  obtain ⟨a,c,hac,hMem⟩ := normalized_two_trial_hits_codimension_one
    (LinearMap.range create) (cut u₀) (cut u₁) hRank
  let v := a • u₀+c • u₁
  have hv : normSq v=1 := by
    unfold v normSq
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      hOrth,hOrth',mul_zero,zero_add,add_zero]
    change a*(a*normSq u₀)+c*(c*normSq u₁)=_
    rw [h₀,h₁,mul_one,mul_one]
    nlinarith only [hac]
  have hEnergy : energy H v ≤ E₁ := by
    unfold energy v
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,hEig₀,hEig₁]
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      hOrth,hOrth',mul_zero,zero_add,add_zero]
    change a*(E₀*(a*normSq u₀))+c*(E₁*(c*normSq u₁)) ≤ _
    rw [h₀,h₁,mul_one,mul_one]
    nlinarith only [mul_le_mul_of_nonneg_left hE (sq_nonneg a),congrArg (fun x : ℝ=>E₁*x) hac]
  have hvMem : cut v ∈ LinearMap.range create := by
    unfold v
    rwa [map_add,map_smul,map_smul]
  obtain ⟨z,hz⟩ := hvMem
  let p := normSq (encode (cut v))
  have hp : m ≤ p := hTail v hv hEnergy
  have hp₀ : 0 < p := hm.trans_le hp
  have hpCross : p=prep z⬝ᵥ(b *ᵥ v) := by
    unfold p
    rw [← hProjection v,← hz,hCreate,Matrix.dotProduct_transpose_mulVec]
  have hpCoer : ℓ*normSq (prep z) ≤ p := by
    have H := hCoer z
    rw [hz] at H
    exact H
  have H1 : p^2 ≤ normSq (prep z)*normSq (b *ᵥ v) := by
    rw [hpCross]
    exact state_cauchy_squared _ _
  have hNorm : ℓ*p ≤ normSq (b *ᵥ v) := by
    apply (mul_le_mul_iff_right₀ hp₀).1
    calc
      _ = ℓ*p^2 := by ring
      _ ≤ ℓ*(normSq (prep z)*normSq (b *ᵥ v)) := mul_le_mul_of_nonneg_left H1 hℓ
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hpCoer (normSq_nonneg _)
  have hTerm := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hp hℓ).trans hNorm) hΔ
  exact (add_le_add (le_refl Elow) (by simpa only [mul_assoc] using hTerm : Δ*ℓ*m ≤ Δ*normSq (b *ᵥ v))).trans
    ((hLow v hv).trans hEnergy)

#print axioms finite_first_level_lower_of_prefix_creation
end SAQG.Full.Dynamics.DoubleArm
