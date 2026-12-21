import Quantum.ResponseCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

open Matrix
open scoped BigOperators Matrix
namespace SAQG.Quantum

/-- Real Majorana frame with tangent directions 0 and 3. -/
def gamma0 {K : Type*} [Ring K] : Matrix (Fin 4) (Fin 4) K :=
    !![0,0,1,0; 0,0,0,1; -1,0,0,0; 0,-1,0,0]
def gamma1 {K : Type*} [Ring K] : Matrix (Fin 4) (Fin 4) K :=
    !![0,0,1,0; 0,0,0,-1; 1,0,0,0; 0,-1,0,0]
def gamma2 {K : Type*} [Ring K] : Matrix (Fin 4) (Fin 4) K :=
    !![0,0,0,1; 0,0,1,0; 0,1,0,0; 1,0,0,0]
def gamma3 {K : Type*} [Ring K] : Matrix (Fin 4) (Fin 4) K :=
    diagonal ![1,1,-1,-1]

def guideReflect {K : Type*} [Ring K] : Matrix (Fin 4) (Fin 4) K :=
  gamma0 * gamma3 * gamma1

theorem guideReflect_diagonal {K : Type*} [Ring K] :
    (guideReflect : Matrix (Fin 4) (Fin 4) K) = diagonal ![-1,1,-1,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [guideReflect, gamma0, gamma1, gamma3, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply, Matrix.vecMul_diagonal]

theorem guideReflect_sq {K : Type*} [Ring K] :
    (guideReflect : Matrix (Fin 4) (Fin 4) K)^2 = 1 := by
  rw [guideReflect_diagonal, pow_two, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr
  funext i
  fin_cases i <;> simp

theorem guideReflect_commutes_tangent {K : Type*} [Ring K] :
    Commute (guideReflect : Matrix (Fin 4) (Fin 4) K) (gamma0) ∧
    Commute (guideReflect : Matrix (Fin 4) (Fin 4) K) (gamma3) := by
  rw [guideReflect_diagonal]
  constructor <;> apply Matrix.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;>
    simp [gamma0, gamma2, gamma3, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.vecMul_diagonal]

theorem guideReflect_normal_odd {K : Type*} [Ring K] :
    (guideReflect : Matrix (Fin 4) (Fin 4) K)*gamma2 =
      -(gamma2*guideReflect) := by
  rw [guideReflect_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma0, gamma2, gamma3, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.vecMul_diagonal]

/-- Precisely the two real components of the negative eigenspace. -/
theorem guide_negative_components (ψ : Fin 4 → ℝ) :
    (guideReflect : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ ψ = -ψ ↔
      ψ 1 = 0 ∧ ψ 3 = 0 := by
  rw [guideReflect_diagonal]
  constructor
  · intro h
    have h1 := congrFun h (1 : Fin 4)
    have h3 := congrFun h (3 : Fin 4)
    simp [Matrix.mulVec_diagonal] at h1 h3
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1,h3⟩
    funext i
    fin_cases i <;> simp_all [Matrix.mulVec_diagonal]

noncomputable def massInterpolation (d e u : ℝ) : ℝ :=
  u*d^2+(1-u)*e^2

theorem majorana_square_identity (d e u : ℝ) :
    massInterpolation d e u - u*(1-u)*(d+e)^2 = (u*d-(1-u)*e)^2 := by
  unfold massInterpolation
  ring

noncomputable def scalarInertiaKernel (d e A u : ℝ) : ℝ :=
  ((d+e)*A)^2 * u*(1-u)/(massInterpolation d e u)^2

noncomputable def majoranaInertiaKernel (d e A u : ℝ) : ℝ :=
  A^2*(u*d-(1-u)*e)^2/(massInterpolation d e u)^2

theorem scalarInertiaKernel_pos (d e A u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ scalarInertiaKernel d e A u := by
  unfold scalarInertiaKernel
  apply div_nonneg _ (sq_nonneg _)
  exact mul_nonneg (mul_nonneg (sq_nonneg _) hu) (by linarith)

theorem majoranaInertiaKernel_pos (d e A u : ℝ) :
    0 ≤ majoranaInertiaKernel d e A u := by unfold majoranaInertiaKernel; positivity

theorem majorana_diagonal_kernel (d A u : ℝ) (hd : d ≠ 0) :
    majoranaInertiaKernel d d A u = (A/d)^2*(2*u-1)^2 := by
  unfold majoranaInertiaKernel massInterpolation
  have h : u*d^2+(1-u)*d^2 = d^2 := by ring
  rw [h]
  field_simp
  ring

theorem euler_kinetic_bound {ι : Type*} [Fintype ι] (c m : ι → ℝ)
    (Z off g : ℝ) (hc : ∀ i, 0 ≤ c i) (hoff : 0 ≤ off) (hg : 0 ≤ g)
    (hZ : Z = g*(∑ i, c i*(m i)^2)+off) :
    (g*∑ i, c i*m i)^2 ≤ g*(∑ i, c i)*Z := by
  have hs i : (Real.sqrt (c i))^2 = c i := Real.sq_sqrt (hc i)
  let f := fun i => Real.sqrt (c i)
  let h := fun i => f i*m i
  have ha i : f i*h i = c i*m i := by dsimp [f,h]; rw [← mul_assoc, ← sq, hs i]
  have hb i : f i^2 = c i := hs i
  have hd i : h i^2 = c i*(m i)^2 := by dsimp [h,f]; rw [mul_pow,hs i]
  have he := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f h
  simp only [ha,hb,hd] at he
  have hsum : 0 ≤ ∑ i, c i := Finset.sum_nonneg (fun i _ => hc i)
  rw [hZ,mul_pow]
  have hx := mul_le_mul_of_nonneg_left he (sq_nonneg g)
  nlinarith only [hx, mul_nonneg (mul_nonneg hg hsum) hoff]

theorem isolated_extra_inertia_positive (hbar pi x z : ℝ)
    (hh : 0 < hbar) (hp : 0 < pi) (hx : 0 < x) (hz : x < z) :
    0 < hbar/(32*pi*z)*(1/x-1/z) := by
  have hz0 := hx.trans hz
  apply mul_pos (by positivity)
  apply sub_pos.mpr
  exact (one_div_lt_one_div_of_lt hx hz)

theorem radiative_mismatch_nonzero (epsilon a b : ℝ)
    (h : 0 < epsilon) (ha : 0 < a) (hb : 0 < b) :
    0 < 4*((1+epsilon)^2-1)*a*b := by
  have hp : 0 < (1+epsilon)^2-1 := by nlinarith only [h, sq_nonneg epsilon]
  positivity

end SAQG.Quantum
