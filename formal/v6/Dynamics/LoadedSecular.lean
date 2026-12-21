import Dynamics.LoadedPair
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! The secular law and the exact projector residue for the *actual*
rank-one loaded spectral port, without choosing a differentiable basis. -/
namespace SAQG.Full.Dynamics.LoadedSecular
open SAQG.Quantum Matrix Set Filter
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 850000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def baseGap (S : SpectralPort ι) (i : ι) : ℝ := S.mass i^2

def secular (S : SpectralPort ι) (t : ℝ) : ℝ :=
  ∑ i, S.w i/(baseGap S i-t)

def secularSlope (S : SpectralPort ι) (t : ℝ) : ℝ :=
  ∑ i, S.w i/(baseGap S i-t)^2

def eigenVec (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (i : ι) : ι → ℝ :=
  Matrix.col (loaded_posDef S c hc).isHermitian.eigenvectorUnitary i

private theorem eigenVec_mul (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (i : ι) :
    loadedSquaredMass S c *ᵥ eigenVec S c hc i =
      ((loadedPort S c hc).mass i) • eigenVec S c hc i := by
  unfold eigenVec
  rw [Matrix.IsHermitian.eigenvectorUnitary_col_eq]
  exact (loaded_posDef S c hc).isHermitian.mulVec_eigenvectorBasis i

theorem eigenVec_orthogonal (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (i j : ι) :
    eigenVec S c hc i ⬝ᵥ eigenVec S c hc j = if i = j then 1 else 0 := by
  let U : Matrix ι ι ℝ := (loaded_posDef S c hc).isHermitian.eigenvectorUnitary
  have hU : Uᵀ*U = 1 := by
    rw [transpose_star_real]
    exact Unitary.coe_star_mul_self (loaded_posDef S c hc).isHermitian.eigenvectorUnitary
  have H := congrFun₂ hU i j
  change (Uᵀ*U) i j = (1 : Matrix ι ι ℝ) i j at H
  simpa only [eigenVec,Matrix.col_apply,dotProduct,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.one_apply] using H

theorem loaded_weight_overlap (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (i : ι) :
    (loadedPort S c hc).p i = (spectralColumn S ⬝ᵥ eigenVec S c hc i)^2 := by
  unfold SpectralPort.p loadedPort SpectralPort.fromSupport
  rw [dotProduct_comm]
  rfl

theorem loaded_coordinate_equation (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (i j : ι) :
    (baseGap S j-(loadedPort S c hc).mass i)*eigenVec S c hc i j =
      -c*spectralColumn S j*(spectralColumn S ⬝ᵥ eigenVec S c hc i) := by
  have hE := congrFun (eigenVec_mul S c hc i) j
  unfold loadedSquaredMass at hE
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_diagonal,
    Matrix.vecMulVec_mulVec,op_smul_eq_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hE
  unfold baseGap
  nlinarith only [hE]

theorem loaded_eigenvalue_avoids_base (S : SpectralPort ι) (c : ℝ) (hc : 0 < c)
    (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) (i j : ι) :
    (loadedPort S c hc.le).mass i ≠ baseGap S j := by
  intro h
  let u := eigenVec S c hc.le i
  let α := spectralColumn S ⬝ᵥ u
  have hj : 0 < spectralColumn S j := Real.sqrt_pos.mpr (hv j)
  have hJ := loaded_coordinate_equation S c hc.le i j
  change (baseGap S j-(loadedPort S c hc.le).mass i)*u j = -c*spectralColumn S j*α at hJ
  rw [h,sub_self,zero_mul] at hJ
  have hα : α = 0 := (mul_eq_zero.mp hJ.symm).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr hc.ne') hj.ne')
  have hU (k : ι) (hk : k ≠ j) : u k = 0 := by
    have hK := loaded_coordinate_equation S c hc.le i k
    change (baseGap S k-(loadedPort S c hc.le).mass i)*u k = -c*spectralColumn S k*α at hK
    rw [h,hα,mul_zero] at hK
    exact (mul_eq_zero.mp hK).resolve_left (sub_ne_zero.mpr (hd.ne hk))
  have hsum : α = spectralColumn S j*u j := by
    unfold α dotProduct
    apply Finset.sum_eq_single j
    · exact fun k _ hk => by simp [hU k hk]
    · simp
  have huj : u j = 0 := (mul_eq_zero.mp (hsum.symm.trans hα)).resolve_left hj.ne'
  have hu : u = 0 := by
    ext k
    by_cases hk : k = j
    · simpa [hk] using huj
    · exact hU k hk
  have hp := eigenVec_orthogonal S c hc.le i i
  change u ⬝ᵥ u = _ at hp
  simp [hu] at hp

private theorem eigenVec_formula (S : SpectralPort ι) (c : ℝ) (hc : 0 < c)
    (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) (i j : ι) :
    let t := (loadedPort S c hc.le).mass i
    let u := eigenVec S c hc.le i
    let α := spectralColumn S ⬝ᵥ u
    u j = (-c*α)*(spectralColumn S j/(baseGap S j-t)) := by
  intro t u α
  have hNZ : baseGap S j-t ≠ 0 :=
    sub_ne_zero.mpr (loaded_eigenvalue_avoids_base S c hc hv hd i j).symm
  rw [← mul_div_assoc]
  apply (eq_div_iff hNZ).2
  have hh := loaded_coordinate_equation S c hc.le i j
  change (baseGap S j-t)*u j = -c*spectralColumn S j*α at hh
  calc
    u j*(baseGap S j-t) = (baseGap S j-t)*u j := mul_comm _ _
    _ = -c*spectralColumn S j*α := hh
    _ = _ := by ring

private theorem loaded_overlap_nonzero (S : SpectralPort ι) (c : ℝ) (hc : 0 < c)
    (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) (i : ι) :
    spectralColumn S ⬝ᵥ eigenVec S c hc.le i ≠ 0 := by
  intro h
  have hu : eigenVec S c hc.le i = 0 := by
    ext j
    rw [eigenVec_formula S c hc hv hd i j,h,mul_zero,zero_mul]
    rfl
  have hp := eigenVec_orthogonal S c hc.le i i
  simp [hu] at hp

/-- Every actual positive-load eigenvalue solves the rational secular
equation, with no collision with the unloaded distinct discrete poles. -/
theorem loaded_secular_equation (S : SpectralPort ι) (c : ℝ) (hc : 0 < c)
    (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) (i : ι) :
    secular S ((loadedPort S c hc.le).mass i) = -c⁻¹ := by
  let t := (loadedPort S c hc.le).mass i
  let u := eigenVec S c hc.le i
  let α := spectralColumn S ⬝ᵥ u
  have hα : α ≠ 0 := loaded_overlap_nonzero S c hc hv hd i
  have h : α = (-c*α)*secular S t := by
    change (∑ j, spectralColumn S j*u j) = _
    unfold secular
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hu : u j = (-c*α)*(spectralColumn S j/(baseGap S j-t)) :=
      eigenVec_formula S c hc hv hd i j
    rw [hu,← spectralColumn_sq S j]
    change spectralColumn S j*((-c*α)*(spectralColumn S j/(baseGap S j-t))) =
      (-c*α)*(spectralColumn S j^2/(baseGap S j-t))
    ring
  have hC : -c*secular S t = 1 := by
    apply mul_right_cancel₀ hα
    calc
      (-c*secular S t)*α = (-c*α)*secular S t := by ring
      _ = α := h.symm
      _ = 1*α := by ring
  apply mul_left_cancel₀ (neg_ne_zero.mpr hc.ne')
  rw [hC, neg_mul_neg, mul_inv_cancel₀ hc.ne']

/-- Exact norm-derived projector weight of the true loaded frame. -/
theorem loaded_weight_secular (S : SpectralPort ι) (c : ℝ) (hc : 0 < c)
    (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) (i : ι) :
    (loadedPort S c hc.le).p i =
      (c^2*secularSlope S ((loadedPort S c hc.le).mass i))⁻¹ := by
  let t := (loadedPort S c hc.le).mass i
  let u := eigenVec S c hc.le i
  let α := spectralColumn S ⬝ᵥ u
  have hU : u ⬝ᵥ u = 1 := by simpa [u] using eigenVec_orthogonal S c hc.le i i
  have h : u ⬝ᵥ u = (c^2*α^2)*secularSlope S t := by
    unfold dotProduct secularSlope
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change eigenVec S c hc.le i j*eigenVec S c hc.le i j = _
    rw [eigenVec_formula S c hc hv hd i j,← spectralColumn_sq S j]
    change ((-c*α)*(spectralColumn S j/(baseGap S j-t)))*
       ((-c*α)*(spectralColumn S j/(baseGap S j-t))) =
      (c^2*α^2)*(spectralColumn S j^2/(baseGap S j-t)^2)
    have hn : baseGap S j-t ≠ 0 :=
      sub_ne_zero.mpr (loaded_eigenvalue_avoids_base S c hc hv hd i j).symm
    field_simp [hn]
  have hw : α^2*(c^2*secularSlope S t) = 1 := by
    rw [← hU, h]
    ring
  have hne : c^2*secularSlope S t ≠ 0 := by intro hh; simp [hh] at hw
  rw [loaded_weight_overlap]
  rw [← one_div]
  exact (eq_div_iff hne).2 hw

theorem loaded_simple (S : SpectralPort ι) (c : ℝ) (hc : 0 < c)
    (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) :
    Function.Injective (loadedPort S c hc.le).mass := by
  intro i j ht
  by_contra hne
  let a := spectralColumn S ⬝ᵥ eigenVec S c hc.le i
  let b := spectralColumn S ⬝ᵥ eigenVec S c hc.le j
  have h : b • eigenVec S c hc.le i = a • eigenVec S c hc.le j := by
    ext k
    simp only [Pi.smul_apply,smul_eq_mul,eigenVec_formula S c hc hv hd,ht]
    change b*((-c*a)*_) = a*((-c*b)*_)
    ring
  have H := congrArg (fun v : ι → ℝ => v ⬝ᵥ eigenVec S c hc.le j) h
  rw [smul_dotProduct,smul_dotProduct,eigenVec_orthogonal,eigenVec_orthogonal,
    ite_eq_right hne,ite_eq_left rfl,smul_zero,smul_eq_mul,mul_one] at H
  exact loaded_overlap_nonzero S c hc hv hd i H.symm

omit [DecidableEq ι] in
theorem secular_hasDerivAt (S : SpectralPort ι) (t : ℝ) (h : ∀ i, t ≠ baseGap S i) :
    HasDerivAt (secular S) (secularSlope S t) t := by
  unfold secular secularSlope
  apply HasDerivAt.fun_sum
  intro i _
  have hi : baseGap S i-t ≠ 0 := sub_ne_zero.mpr (h i).symm
  have hy : HasDerivAt (fun y : ℝ => baseGap S i-y) (-1) t := by
    exact (hasDerivAt_id t).const_sub (baseGap S i)
  have hD := (hasDerivAt_const t (S.w i)).div hy hi
  convert hD using 1
  ring

#print axioms eigenVec_orthogonal
#print axioms loaded_eigenvalue_avoids_base
#print axioms loaded_secular_equation
#print axioms loaded_weight_secular
#print axioms loaded_simple
#print axioms secular_hasDerivAt

end
end SAQG.Full.Dynamics.LoadedSecular
