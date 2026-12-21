import Dynamics.LoadedPair
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! §30.3 (8191–8204): the exact positive-intercept downdate and
the reciprocal calibration of that same loaded port. -/
namespace SAQG.Full.Dynamics.MovingShearPositiveIntercept
open SAQG.Quantum Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 800000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def preparedInverse (d v : ι → ℝ) : ℝ := ∑ i, v i^2/d i

def unloadedBefore (d v : ι → ℝ) (x : ℝ) : Matrix ι ι ℝ :=
  diagonal d-x • vecMulVec v v

theorem original_positive_intercept_preparation (d v : ι → ℝ) (x : ℝ)
    (hd : ∀ i, 0<d i) (hx : 0≤x)
    (h : x*preparedInverse d v<1) :
    (unloadedBefore d v x).PosDef ∧ unloadedBefore d v x+x • vecMulVec v v=diagonal d := by
  refine ⟨?_,sub_add_cancel _ _⟩
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    by_cases hij : i=j
    · subst j; simp [unloadedBefore,Matrix.conjTranspose_apply]
    · have hji : j≠i := Ne.symm hij
      simp [unloadedBefore,Matrix.conjTranspose_apply,Matrix.diagonal_apply_ne _ hji,
        Matrix.diagonal_apply_ne _ hij,Matrix.vecMulVec_apply,mul_comm]
  intro y hy
  let A := ∑ i, d i*y i^2
  let C := preparedInverse d v
  let e := v ⬝ᵥ y
  have hPos : 0<A := by
    have he : ∃ i, y i ≠ 0 := by
      by_contra! hz
      exact hy (funext hz)
    obtain ⟨i,hi⟩ := he
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hd i).le (sq_nonneg _))
      ⟨i,Finset.mem_univ _,mul_pos (hd i) (sq_pos_of_ne_zero hi)⟩
  let f := fun i => v i/Real.sqrt (d i)
  let g := fun i => y i*Real.sqrt (d i)
  have hfg : ∑ i, f i*g i=e := by
    unfold e dotProduct
    apply Finset.sum_congr rfl
    intro i _
    unfold f g
    field_simp [(Real.sqrt_pos.mpr (hd i)).ne']
  have hf : ∑ i, f i^2=C := by
    unfold C preparedInverse
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    rw [div_pow,Real.sq_sqrt (hd i).le]
  have hg : ∑ i, g i^2=A := by
    unfold A
    apply Finset.sum_congr rfl
    intro i _
    unfold g
    rw [mul_pow,Real.sq_sqrt (hd i).le,mul_comm]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  rw [hfg,hf,hg] at hCS
  have hQ : star y ⬝ᵥ (unloadedBefore d v x *ᵥ y) = A-x*e^2 := by
    have hs : star y=y := by ext i; rfl
    rw [hs,unloadedBefore,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,
      op_smul_eq_smul,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      dotProduct_comm y v]
    have hD : y ⬝ᵥ (diagonal d *ᵥ y)=A := by
      unfold dotProduct A
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mulVec_diagonal]
      ring
    rw [hD]
    change A-x*(e*e)=A-x*e^2
    ring
  rw [hQ]
  have hB : 0<1-x*C := sub_pos.mpr h
  linarith [mul_le_mul_of_nonneg_left hCS hx,mul_pos hB hPos]

theorem original_loaded_static_inverse_at_intercept (S : SpectralPort ι) (x : ℝ) (hx : 0≤x) :
    (∑ i, (loadedPort S x hx).p i/(loadedPort S x hx).mass i)⁻¹ = (S.T 0)⁻¹+x := by
  have hp : 0<S.T 0 := by
    rw [S.exact_positive_decomposition 0 le_rfl]
    have he : ∃ i, 0<S.w i := by
      by_contra! hz
      have hZ (i : ι) : S.w i=0 := le_antisymm (hz i) (S.w_nonneg i)
      simpa [hZ] using S.w_unit
    obtain ⟨i,hi⟩ := he
    have hM (j : ι) : 0 < 0+S.mass j^2 := by have := S.positive j; positivity
    exact Finset.sum_pos' (fun j _ => div_nonneg (S.w_nonneg j) (hM j).le)
      ⟨i,Finset.mem_univ _, div_pos hi (hM i)⟩
  have he := loaded_spectral_port S x 0 hx le_rfl
  simp only [zero_add] at he
  rw [← he,compressedPort,S.dynamics_T,inv_div]
  rw [add_div, mul_div_assoc,div_self hp.ne',mul_one,one_div]

#print axioms original_positive_intercept_preparation
#print axioms original_loaded_static_inverse_at_intercept
end
end SAQG.Full.Dynamics.MovingShearPositiveIntercept
