import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Lines 9264–9280. The reduced Gaussian determinant is obtained from
the actual finite free-energy-normalized pencil, not chosen to have the
same asymptotic. The finite-rank calculation does not identify the
channel Gaussian vacuum with the microscopic composite vacuum. -/
namespace SAQG.Release.Section35Gaussian
open Matrix
noncomputable section
set_option maxHeartbeats 1000000

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def measuredColumns (a : A→ℝ) (b : B→ℝ) : Matrix (A⊕B) (Fin 2) ℝ :=
  Matrix.of (fun j k => Sum.elim
    (fun i => if k=0 then a i else 0)
    (fun i => if k=0 then 0 else b i) j)

def physicalBare (d c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![d,c;c,0]

def normalizedGaussian (a : A→ℝ) (b : B→ℝ) (d c : ℝ) :
    Matrix (A⊕B) (A⊕B) ℝ :=
  1+(measuredColumns a b*physicalBare d c)*(measuredColumns a b)ᵀ

omit [DecidableEq A] [DecidableEq B] in
theorem actual_two_family_columns_gram (a : A→ℝ) (b : B→ℝ) :
    (measuredColumns a b)ᵀ*measuredColumns a b =
      !![(∑ i,a i^2),0;0,(∑ j,b j^2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, measuredColumns, Function.swap, pow_two]

theorem source_normalized_gaussian_det (a : A→ℝ) (b : B→ℝ) (d c : ℝ) :
    (normalizedGaussian a b d c).det =
      1+(d-c^2*(∑ j,b j^2))*(∑ i,a i^2) := by
  unfold normalizedGaussian
  rw [Matrix.det_one_add_mul_comm,←Matrix.mul_assoc,actual_two_family_columns_gram]
  have h :
      (1+!![(∑ i,a i^2),0;0,(∑ j,b j^2)]*physicalBare d c : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1+(∑ i,a i^2)*d,(∑ i,a i^2)*c;(∑ j,b j^2)*c,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.add_apply, physicalBare]
  rw [h,Matrix.det_fin_two_of]
  ring

theorem original_finite_gaussian_kinetic_normalized_ratio
    (v s : A→ℝ) (ν t : B→ℝ) (η τ χ z : ℝ)
    (hs : ∀ i, 0<s i+z) (ht : ∀ j, 0<t j+z) (hν : ∀ j, 0≤ν j)
    (hτ : τ*(∑ j, ν j/(t j))=1) :
    let a := fun i => v i/Real.sqrt (s i+z)
    let b := fun j => Real.sqrt (ν j/(t j+z))
    let V := ∑ i, v i^2/(s i+z)
    let R := ∑ j, ν j/(t j+z)
    let u := η^2*τ^2*(∑ j, ν j/(t j))-χ*z
    let B₀ := ∑ i, v i^2
    let T := η^2*τ*(1-τ*R)-χ*z
    (normalizedGaussian a b u (η*τ)).det=1+T*V ∧
    (normalizedGaussian v (fun _ : B => 0) (-χ) 0).det=1-χ*B₀ ∧
    (normalizedGaussian a b u (η*τ)).det /
      (normalizedGaussian v (fun _ : B => 0) (-χ) 0).det=(1+T*V)/(1-χ*B₀) := by
  intro a b V R u B₀ T
  have hVa : (∑ i,a i^2)=V := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [a]
    rw [div_pow,Real.sq_sqrt (hs i).le]
  have hRb : (∑ j,b j^2)=R := by
    apply Finset.sum_congr rfl
    intro j _
    exact Real.sq_sqrt (div_nonneg (hν j) (ht j).le)
  have hU : u-(η*τ)^2*R=T := by
    unfold u T
    linear_combination (η^2*τ)*hτ
  have hdet := source_normalized_gaussian_det a b u (η*τ)
  rw [hVa,hRb,hU] at hdet
  have hkin : (normalizedGaussian v (fun _ : B => 0) (-χ) 0).det=1-χ*B₀ := by
    rw [source_normalized_gaussian_det]
    unfold B₀
    ring
  exact ⟨hdet,hkin,by rw [hdet,hkin]⟩

#print axioms actual_two_family_columns_gram
#print axioms source_normalized_gaussian_det
#print axioms original_finite_gaussian_kinetic_normalized_ratio
end
end SAQG.Release.Section35Gaussian
