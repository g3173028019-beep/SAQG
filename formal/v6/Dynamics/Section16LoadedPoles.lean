import Dynamics.LowestLoadedChart
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! §16, eqs. pole:weights, pole:rank, pole:edge. Actual rank-one matrix:
a determinant ratio on the literal Euclidean half-line, exact pole
multiplicities in the characteristic polynomial, and strict lower
edge versus the same measured static compliance. -/
namespace SAQG.Full.Dynamics.Section16LoadedPoles
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open Matrix Polynomial Set
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 920000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def shiftedMass (S : SpectralPort ι) (c l : ℝ) : Matrix ι ι ℝ :=
  loadedSquaredMass S c + l • (1 : Matrix ι ι ℝ)

private theorem zero_shifted_diagonal (S : SpectralPort ι) (l : ℝ) :
    shiftedMass S 0 l = diagonal (fun i=>l+baseGap S i) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [shiftedMass,loadedSquaredMass,baseGap,add_comm]
  · simp [shiftedMass,loadedSquaredMass,baseGap,h]

theorem loaded_det_per_copy (S : SpectralPort ι) (c l : ℝ) (hl : 0≤l) :
    (shiftedMass S c l).det=(shiftedMass S 0 l).det*(1+c*S.T l) := by
  let d := fun i=>l+baseGap S i
  let v := spectralColumn S
  let u := fun i=>c*v i/d i
  have hd (i : ι) : 0<d i := by
    dsimp [d,baseGap]
    have := S.positive i
    positivity
  have hf : shiftedMass S c l =
      diagonal d * (1+replicateCol Unit u*replicateRow Unit v) := by
    rw [Matrix.mul_add,Matrix.mul_one,← Matrix.vecMulVec_eq Unit]
    ext i j
    have huv : d i*(u i*v j)=c*(v i*v j) := by dsimp [u]; field_simp [(hd i).ne']
    by_cases h : i=j
    · subst j
      simp only [shiftedMass,loadedSquaredMass,Matrix.add_apply,Matrix.diagonal_apply_eq,
        Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one,Matrix.diagonal_mul,
        Matrix.vecMulVec_apply,huv]
      change S.mass i^2+c*(v i*v i)+l=d i+c*(v i*v i)
      dsimp [d,baseGap]
      ring
    · simp only [shiftedMass,loadedSquaredMass,Matrix.add_apply,Matrix.diagonal_apply_ne _ h,
        Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_ne h,mul_zero,add_zero,zero_add,
        Matrix.diagonal_mul,Matrix.vecMulVec_apply,huv]
      rfl
  rw [hf,Matrix.det_mul,Matrix.det_one_add_replicateCol_mul_replicateRow,zero_shifted_diagonal]
  have hT : v ⬝ᵥ u = c*S.T l := by
    rw [S.exact_positive_decomposition l hl,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change v i*(c*v i/d i)=c*(S.w i/d i)
    rw [← spectralColumn_sq S i]
    change v i*(c*v i/d i)=c*(v i^2/d i)
    ring
  rw [hT]

theorem loaded_det_ratio (S : SpectralPort ι) (c l : ℝ) (hl : 0≤l) :
    (shiftedMass S c l).det/(shiftedMass S 0 l).det=1+c*S.T l := by
  have h : (shiftedMass S 0 l).det≠0 := by
    rw [zero_shifted_diagonal,Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 (fun i _ => by
      have := S.positive i
      unfold baseGap
      positivity)
  rw [loaded_det_per_copy S c l hl,mul_comm,(mul_div_cancel_right₀ _ h)]

/-- Literal finite loaded eigenvalues and multiplicities, including zero
load. This is an equality of polynomials, not just of zero sets. -/
theorem loaded_characteristic_polynomial (S : SpectralPort ι) (c : ℝ) (hc : 0≤c) :
    (loadedSquaredMass S c).charpoly =
      ∏ i, (X-C ((loadedPort S c hc).mass i)) := by
  let B := loadedSquaredMass S c
  let D := diagonal (loadedPort S c hc).mass
  let U : Matrix ι ι ℝ := (loaded_posDef S c hc).isHermitian.eigenvectorUnitary
  have hU : U*Uᵀ=1 := by
    rw [transpose_star_real]
    exact Unitary.coe_mul_star_self (loaded_posDef S c hc).isHermitian.eigenvectorUnitary
  have hD : Uᵀ*B*U=D := support_orthonormal_diagonalization B (loaded_posDef S c hc)
  have hd : U.det≠0 := by
    intro hz
    have H := congrArg Matrix.det hU
    rw [Matrix.det_mul,hz,zero_mul,Matrix.det_one] at H
    exact zero_ne_one H
  have hcomm : B*U=U*D := by
    rw [← hD,← Matrix.mul_assoc,← Matrix.mul_assoc,hU,Matrix.one_mul]
  rw [Matrix.charpoly_eq_of_mul_eq_mul hd hcomm,Matrix.charpoly_diagonal]

variable [Nonempty ι]

theorem loaded_rayleigh_first (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0≤x) :
    lowest S x ≤ baseGap S B.first+x*S.w B.first := by
  let y : ι→ℝ := Pi.single B.first 1
  have hy : y ⬝ᵥ y=1 := by simp [y]
  have h := spectral_lower_for_vector S x hx y (lowest S x)
    (fun i => Or.inl (by rw [lowest_eq S x hx]; exact firstIndex_min S x hx i))
  rw [hy,mul_one] at h
  have hE : energy S x y = baseGap S B.first+x*S.w B.first := by
    unfold energy loadedSquaredMass
    rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,op_smul_eq_smul]
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul]
    simp only [y,Matrix.diagonal_mulVec_single,dotProduct_single,single_dotProduct,
      Pi.single_eq_same,mul_one,one_mul,smul_eq_mul,baseGap]
    rw [← spectralColumn_sq S B.first,pow_two]
    ring
  rw [hE] at h
  exact h

omit [Nonempty ι] in
theorem unloaded_harmonic_first_strict (S : SpectralPort ι) (B : BaseFirstTwo S)
    (hsecond : 0<S.w B.second) :
    baseGap S B.first < (S.T 0)⁻¹ := by
  have hG (i : ι) : 0<baseGap S i := by unfold baseGap; have := S.positive i; positivity
  have hle (i : ι) : baseGap S B.first≤baseGap S i := by
    by_cases h : i=B.first
    · simp [h]
    · exact (B.strictly_first i h).le
  have hT : S.T 0=∑ i, S.w i/baseGap S i := by
    simpa only [baseGap,zero_add] using (S.exact_positive_decomposition 0 le_rfl)
  have hpos : 0<S.T 0 := by
    rw [hT]
    exact Finset.sum_pos' (fun i _=>div_nonneg (S.w_nonneg i) (hG i).le)
      ⟨B.second,Finset.mem_univ _,div_pos hsecond (hG _)⟩
  have hlt : S.T 0 < (baseGap S B.first)⁻¹ := by
    rw [hT,← one_mul ((baseGap S B.first)⁻¹),← S.w_unit,Finset.sum_mul]
    simp only [← div_eq_mul_inv]
    refine Finset.sum_lt_sum (fun i _=> ?_) ?_
    · rw [div_le_div_iff₀ (hG i) (hG B.first)]
      exact mul_le_mul_of_nonneg_left (hle i) (S.w_nonneg i)
    · refine ⟨B.second,Finset.mem_univ _,?_⟩
      rw [div_lt_div_iff₀ (hG B.second) (hG B.first)]
      exact mul_lt_mul_of_pos_left (B.strictly_first _ B.different.symm) hsecond
  simpa only [inv_inv] using (inv_lt_inv₀ (inv_pos.2 (hG B.first)) hpos).2 hlt

theorem actual_pole_edge_strict (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ)
    (hx : 0≤x) (hsecond : 0<S.w B.second) :
    4*lowest S x ≤ 4*(baseGap S B.first+x*S.w B.first) ∧
    4*(baseGap S B.first+x*S.w B.first) < 4*((S.T 0)⁻¹+x) := by
  refine ⟨mul_le_mul_of_nonneg_left (loaded_rayleigh_first S B x hx) (by norm_num),?_⟩
  have hw : S.w B.first≤1 := by
    rw [← S.w_unit]
    exact Finset.single_le_sum (fun i _=>S.w_nonneg i) (Finset.mem_univ _)
  have hmul : x*S.w B.first≤x := by simpa using mul_le_mul_of_nonneg_left hw hx
  have hh := unloaded_harmonic_first_strict S B hsecond
  linarith

#print axioms loaded_det_ratio
#print axioms loaded_characteristic_polynomial
#print axioms unloaded_harmonic_first_strict
#print axioms actual_pole_edge_strict
end
end SAQG.Full.Dynamics.Section16LoadedPoles
