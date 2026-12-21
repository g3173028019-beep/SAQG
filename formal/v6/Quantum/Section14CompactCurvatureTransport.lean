import Quantum.Section14InvariantMetrics

/-! The actual compact normal acceleration transports under the
unitary congruence from §14, as does the visible Gauss contraction.
The normal tensor is differentiated from the genuinely transported
matrix exponential, not defined as a fitted tangent metric. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm
open Matrix NormedSpace
namespace SAQG.Quantum

noncomputable def section14CompactOrbitRay (G : Matrix Triplet Triplet ℂ)
    (X : Section14RealMatrix) (t : ℝ) : Matrix Triplet Triplet ℂ :=
  G*section14CompactRay X t*Gᵀ

theorem section14CompactOrbitRay_acceleration (G : Matrix Triplet Triplet ℂ)
    (X : Section14RealMatrix) :
    deriv (deriv (section14CompactOrbitRay G X)) 0 = G*((-(X*X)).map Complex.ofReal)*Gᵀ := by
  let Z : Matrix Triplet Triplet ℂ := Complex.I • X.map Complex.ofReal
  have hD : deriv (section14CompactOrbitRay G X) =
      fun t : ℝ => G*deriv (section14CompactRay X) t*Gᵀ := by
    funext t
    have hh : HasDerivAt (section14CompactRay X) (exp (t • Z)*Z) t :=
      hasDerivAt_exp_smul_const Z t
    have hEq : section14CompactOrbitRay G X = fun s : ℝ => G*section14CompactRay X s*Gᵀ := rfl
    rw [hEq,((hh.const_mul G).mul_const Gᵀ).deriv,hh.deriv]
  rw [hD,(((section14CompactRay_acceleration X).const_mul G).mul_const Gᵀ).deriv]

noncomputable def section14CompactOrbitSecondForm (G : Matrix Triplet Triplet ℂ)
    (X Y : Section14RealMatrix) : Matrix Triplet Triplet ℂ :=
  (1/2:ℝ) • (deriv (deriv (section14CompactOrbitRay G (X+Y))) 0-
    deriv (deriv (section14CompactOrbitRay G X)) 0-deriv (deriv (section14CompactOrbitRay G Y)) 0)

theorem section14CompactOrbitSecondForm_transports (G : Matrix Triplet Triplet ℂ)
    (X Y : Section14RealMatrix) :
    section14CompactOrbitSecondForm G X Y = G*(section14CompactMeasuredSecondForm X Y).map Complex.ofReal*Gᵀ := by
  unfold section14CompactOrbitSecondForm
  rw [section14CompactOrbitRay_acceleration G (X+Y),section14CompactOrbitRay_acceleration G X,
    section14CompactOrbitRay_acceleration G Y]
  let L := ( -((X+Y)*(X+Y))).map Complex.ofReal
  let M := (-(X*X)).map Complex.ofReal
  let N := (-(Y*Y)).map Complex.ofReal
  have hL : (1/2:ℝ) • (G*L*Gᵀ-G*M*Gᵀ-G*N*Gᵀ) =
      G*((1/2:ℝ) • (L-M-N))*Gᵀ := by
    simp only [Matrix.mul_smul,Matrix.smul_mul,mul_sub,sub_mul]
  change (1/2:ℝ) • (G*L*Gᵀ-G*M*Gᵀ-G*N*Gᵀ) = _
  rw [hL]
  have hIn : (1/2:ℝ) • (L-M-N) = (section14CompactMeasuredSecondForm X Y).map Complex.ofReal := by
    ext i j
    simp only [L,M,N,section14CompactMeasuredSecondForm,section14CompactRealNormal_actual,
      Matrix.smul_apply,Matrix.sub_apply,Matrix.map_apply,Complex.ofReal_sub,
      Complex.real_smul,smul_eq_mul,Complex.ofReal_mul] <;> ring
  rw [hIn]

private theorem section14CompactSecondForm_symmetric (X Y : Section14RealMatrix)
    (hX : Xᵀ=X) (hY : Yᵀ=Y) :
    (section14CompactMeasuredSecondForm X Y)ᵀ = section14CompactMeasuredSecondForm X Y := by
  simp only [section14CompactMeasuredSecondForm,section14CompactSecondForm_actual,
    section14CompactSecondForm,Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_mul,hX,hY]
  rw [add_comm]

private theorem section14Complexified_trace_of_pair (X Y : Section14RealMatrix) (hX : Xᵀ=X) :
    (((X.map Complex.ofReal)ᴴ)*(Y.map Complex.ofReal)).trace.re = (X*Y).trace := by
  have hh : (X.map Complex.ofReal)ᴴ = X.map Complex.ofReal := by
    ext i j
    simp only [Matrix.conjTranspose_apply,Matrix.map_apply,Complex.star_def,Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrArg (fun A : Section14RealMatrix => A i j) hX)
  have hP : (X*Y).map Complex.ofReal = X.map Complex.ofReal*Y.map Complex.ofReal := by
    ext i j
    exact RingHom.map_matrix_mul X Y i j Complex.ofRealHom
  rw [hh,← hP]
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.map_apply,← Complex.ofReal_sum,Complex.ofReal_re]

noncomputable def section14CompactOrbitGauss (G : Matrix Triplet Triplet ℂ)
    (X Y : Section14RealMatrix) : ℝ :=
  let N := section14CompactOrbitSecondForm G
  (((N X X)ᴴ)*(N Y Y)).trace.re-(((N X Y)ᴴ)*(N X Y)).trace.re

theorem section14CompactOrbitGauss_actual (G : Matrix Triplet Triplet ℂ)
    (X Y : Section14RealMatrix) (hG : Gᴴ*G=1) (hX : Xᵀ=X) (hY : Yᵀ=Y) :
    section14CompactOrbitGauss G X Y = section14FrobSq (section14Comm X Y)/4 := by
  let M := section14CompactMeasuredSecondForm
  unfold section14CompactOrbitGauss
  dsimp only
  simp only [section14CompactOrbitSecondForm_transports,section14CompactFrobenius_congruence G _ _ hG]
  rw [section14Complexified_trace_of_pair (M X X) (M Y Y) (section14CompactSecondForm_symmetric X X hX hX),
      section14Complexified_trace_of_pair (M X Y) (M X Y) (section14CompactSecondForm_symmetric X Y hX hY)]
  exact section14Compact_actual_pointwise_Gauss X Y hX hY

#print axioms section14CompactOrbitRay_acceleration
#print axioms section14CompactOrbitSecondForm_transports
#print axioms section14CompactOrbitGauss_actual
end SAQG.Quantum
