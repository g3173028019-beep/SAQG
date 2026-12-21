import Quantum.Section14Vertex

/-! The actual rest-frame rotation, the exact marked word as the
diagonal exponential operator on one triplet, and the cancellation
when the same transport acts on both chiralities. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm
open Matrix NormedSpace
namespace SAQG.Quantum

theorem section14TraceFree_conjugates (R S A : Matrix Triplet Triplet ℝ)
    (hRS : R*S=1) (hSR : S*R=1) :
    traceFree (R*A*S) = R*traceFree A*S := by
  unfold traceFree
  rw [Matrix.trace_mul_cycle R A S,hSR,one_mul]
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,hRS]

theorem section14Triplet_actual_rotation (a b m L : ℝ)
    (R A : Matrix Triplet Triplet ℝ) (hR : R*Rᵀ=1) (hRt : Rᵀ*R=1) :
    tripletU a b m L (R*A*Rᵀ) =
      R.map Complex.ofReal * tripletU a b m L A * Rᵀ.map Complex.ofReal := by
  let Q := R.map Complex.ofReal
  let P := Rᵀ.map Complex.ofReal
  have hm (A₁ A₂ : Matrix Triplet Triplet ℝ) :
      (A₁*A₂).map Complex.ofReal = A₁.map Complex.ofReal*A₂.map Complex.ofReal := by
    ext i j
    exact RingHom.map_matrix_mul A₁ A₂ i j Complex.ofRealHom
  have ho : (1 : Matrix Triplet Triplet ℝ).map Complex.ofReal = 1 := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.one_apply,h]
  have hQP : Q*P=1 := by change R.map Complex.ofReal*Rᵀ.map Complex.ofReal=1; rw [← hm,hR,ho]
  have hInv : Q⁻¹=P := Matrix.inv_eq_right_inv hQP
  have hUnit : IsUnit Q := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have he : Q.det*P.det=1 := by rw [← Matrix.det_mul,hQP,Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (fun hz => by rw [hz,zero_mul] at he; exact zero_ne_one he)
  have hD : comparisonDisplacement L (R*A*Rᵀ) =
      R*comparisonDisplacement L A*Rᵀ := by
    unfold comparisonDisplacement
    rw [section14TraceFree_conjugates R Rᵀ A hR hRt,Matrix.mul_smul,Matrix.smul_mul]
  let c : ℂ := Complex.I*((Real.sqrt (a*b)/m:ℝ):ℂ)
  change exp (c • (comparisonDisplacement L (R*A*Rᵀ)).map Complex.ofReal) =
    Q * exp (c • (comparisonDisplacement L A).map Complex.ofReal) * P
  rw [hD,hm,hm]
  change exp (c • (Q*(comparisonDisplacement L A).map Complex.ofReal*P)) = _
  rw [← Matrix.smul_mul,← Matrix.mul_smul,← hInv]
  exact Matrix.exp_conj _ _ hUnit

theorem section14MarkedWord_is_actualDiagonalMatrix (a b m : ℝ) (d : Triplet → ℝ)
    (f : ℝ → Triplet → ℂ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let B := diagonal (fun i => Complex.I*(((Real.sqrt (a*b)/m)*d i:ℝ):ℂ))
    markPhase (Real.sqrt a/m) (markShift (Real.sqrt b) d
      (markPhase (-(Real.sqrt a/m)) (markShift (-(Real.sqrt b)) d f))) =
      fun q => exp B *ᵥ f q := by
  dsimp only
  rw [rectangular_mass_mark_word a b m d f ha hb]
  funext q i
  let v (i : Triplet) := Complex.I*(((Real.sqrt (a*b)/m)*d i:ℝ):ℂ)
  have hE : exp (diagonal v) = diagonal (fun i => exp (v i)) :=
    (Matrix.exp_diagonal v).trans (congrArg Matrix.diagonal (Pi.exp_def v))
  change _ = (exp (diagonal v) *ᵥ f q) i
  rw [hE,Matrix.mulVec_diagonal,← Complex.exp_eq_exp_ℂ]
  unfold v
  push_cast
  congr 2
  ring

theorem section14VectorLike_mass_cancels (a b m L : ℝ) (H : Matrix Triplet Triplet ℝ)
    (hH : H.IsHermitian) :
    let U := tripletU a b m L H
    Uᴴ * (m • (1 : Matrix Triplet Triplet ℂ)) * U = m • (1 : Matrix Triplet Triplet ℂ) := by
  let U := tripletU a b m L H
  have hU := (Matrix.mem_specialUnitaryGroup_iff.mp
    (tripletU_is_special_unitary a b m L H hH)).1
  have he : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hU
  change Uᴴ * (m • (1 : Matrix Triplet Triplet ℂ)) * U = _
  rw [Matrix.mul_smul, mul_one, Matrix.smul_mul, he]

#print axioms section14Triplet_actual_rotation
#print axioms section14MarkedWord_is_actualDiagonalMatrix
#print axioms section14VectorLike_mass_cancels
end SAQG.Quantum
