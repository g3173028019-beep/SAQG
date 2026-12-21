import Quantum.Section14MatrixNorm
import Quantum.MarkedCoherence
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Long manuscript §14, lines 4146–4210. The spring midpoint and
the actual common-gap mass insertion are differentiated. The
quoted real phase vertex strips just its explicit factor i.
A triplet is counted once in the literal matrix trace. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm
open Matrix NormedSpace
namespace SAQG.Quantum

theorem section14_twoComparisons_exact (k x y : ℝ) :
    k*(y^2+(y-x)^2)=k*x^2/2+2*k*(y-x/2)^2 := by ring

theorem section14_twoComparisons_unique (k x y : ℝ) (hk : 0 < k) :
    k*(y^2+(y-x)^2) ≤ k*((x/2)^2+(x/2-x)^2) ↔ y=x/2 := by
  rw [section14_twoComparisons_exact,section14_twoComparisons_exact,sub_self,zero_pow (by decide),mul_zero,add_zero]
  constructor
  · intro h
    have hn : 2*k*(y-x/2)^2 = 0 := le_antisymm (by linarith) (by positivity)
    have hp : (y-x/2)^2 = 0 := (mul_eq_zero.mp hn).resolve_left (by positivity)
    rw [pow_two] at hp
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).elim id id)
  · intro h
    rw [h]
    norm_num

theorem section14_relativeMidpoint_translation (k a b y t : ℝ) :
    k*((y+t)-((a+t)+(b+t))/2)^2 = k*(y-(a+b)/2)^2 := by ring

noncomputable def section14SpatialGram (A : Matrix Triplet Triplet ℝ) (t : ℝ) :
    Matrix Triplet Triplet ℝ :=
  (1+t • A)ᵀ*(1+t • A)

theorem section14SpatialGram_rate (A : Matrix Triplet Triplet ℝ) :
    HasDerivAt (section14SpatialGram A) (Aᵀ+A) 0 := by
  have hL : HasDerivAt (fun s : ℝ => 1+s • Aᵀ) Aᵀ 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).smul_const Aᵀ).const_add (1:Matrix Triplet Triplet ℝ)
    rw [one_smul] at h
    exact h
  have hR : HasDerivAt (fun s : ℝ => 1+s • A) A 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).smul_const A).const_add (1:Matrix Triplet Triplet ℝ)
    rw [one_smul] at h
    exact h
  have hEq : section14SpatialGram A = fun t : ℝ => (1+t • Aᵀ)*(1+t • A) := by
    funext t
    simp only [section14SpatialGram,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_smul]
  rw [hEq]
  simpa only [zero_smul,add_zero,mul_one,one_mul] using hL.fun_mul hR

theorem section14_symmetricPolar_linearComparison (A : Matrix Triplet Triplet ℝ)
    (hA : Aᵀ = A) (L : ℝ) :
    HasDerivAt (section14SpatialGram A) (2 • A) 0 ∧
      (1/2:ℝ) • (L • traceFree A) = comparisonDisplacement L (2 • A) := by
  constructor
  · simpa only [hA,two_smul] using section14SpatialGram_rate A
  · ext i j
    simp only [comparisonDisplacement,traceFree,Matrix.trace_smul,Matrix.smul_apply,
      Matrix.sub_apply,smul_eq_mul]
    simp only [two_smul,Matrix.add_apply,Matrix.trace_add]
    ring

theorem section14_comparisonDisplacement_smul (L t : ℝ) (A : Matrix Triplet Triplet ℝ) :
    comparisonDisplacement L (t • A) = t • comparisonDisplacement L A := by
  ext i j
  simp only [comparisonDisplacement,traceFree,Matrix.trace_smul,Matrix.smul_apply,
    Matrix.sub_apply,smul_eq_mul]
  ring

noncomputable def section14PhaseVertex (a b L : ℝ) (A : Matrix Triplet Triplet ℝ) :
    Matrix Triplet Triplet ℝ :=
  Real.sqrt (a*b) • comparisonDisplacement L A

noncomputable def section14LeftRightMass (a b m L : ℝ) (A : Matrix Triplet Triplet ℝ)
    (s : ℝ) : Matrix Triplet Triplet ℂ :=
  m • tripletU a b m L (s • A)

theorem section14LeftRightMass_actualDerivative (a b m L : ℝ) (hm : m ≠ 0)
    (A : Matrix Triplet Triplet ℝ) :
    HasDerivAt (section14LeftRightMass a b m L A)
      (Complex.I • (section14PhaseVertex a b L A).map Complex.ofReal) 0 := by
  let D := (comparisonDisplacement L A).map Complex.ofReal
  let Z := (Complex.I*((Real.sqrt (a*b)/m:ℝ):ℂ)) • D
  have hExp : HasDerivAt (fun s : ℝ => exp (s • Z)) Z 0 := by
    simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using hasDerivAt_exp_smul_const Z (0:ℝ)
  have hScale (s : ℝ) :
      (Complex.I*((Real.sqrt (a*b)/m:ℝ):ℂ)) •
        (comparisonDisplacement L (s • A)).map Complex.ofReal = s • Z := by
    rw [section14_comparisonDisplacement_smul]
    ext i j
    simp only [D,Z,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul]
    ring
  have hEq : section14LeftRightMass a b m L A = fun s : ℝ => m • exp (s • Z) := by
    funext s
    unfold section14LeftRightMass tripletU
    rw [hScale] <;> rfl
  have hVertex : m • Z = Complex.I • (section14PhaseVertex a b L A).map Complex.ofReal := by
    ext i j
    simp only [Z,D,section14PhaseVertex,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
      Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_div]
    have hm' : (m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
    field_simp [hm'] <;> ring
  rw [hEq,← hVertex]
  exact hExp.const_smul m

theorem section14LiteralShearVertex (a b L : ℝ) :
    section14PhaseVertex a b L (shear 1) =
      (Real.sqrt (a*b)*L/4) • (Matrix.single 0 1 1+Matrix.single 1 0 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [section14PhaseVertex,comparisonDisplacement,traceFree,Matrix.trace,
      shear,Fin.sum_univ_three,Matrix.single,Matrix.one_apply] <;> ring

theorem section14Shear_squared_trace_and_density (a b L M : ℝ)
    (hab : 0 ≤ a*b) (hL : L ≠ 0) :
    let V := section14PhaseVertex a b L (shear 1)
    (V*V).trace = a*b*L^2/8 ∧ (M/(Real.pi*L^2))*(V*V).trace = M*a*b/(8*Real.pi) := by
  let V := section14PhaseVertex a b L (shear 1)
  have hTr : (V*V).trace = a*b*L^2/8 := by
    have hs := Real.sq_sqrt hab
    simp only [V,section14LiteralShearVertex,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
      Fin.sum_univ_three,Matrix.smul_apply,Matrix.add_apply]
    norm_num [Matrix.single] <;> linear_combination (L^2/8)*hs
  exact ⟨hTr,by rw [hTr]; field_simp [hL,Real.pi_ne_zero] <;> ring⟩

#print axioms section14_twoComparisons_unique
#print axioms section14_symmetricPolar_linearComparison
#print axioms section14LeftRightMass_actualDerivative
#print axioms section14LiteralShearVertex
#print axioms section14Shear_squared_trace_and_density
end SAQG.Quantum
