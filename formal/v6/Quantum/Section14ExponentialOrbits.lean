import Quantum.Section14InvariantMetrics
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! The invariant metric representatives actually occurring in the
manuscript are genuine congruence orbits of their calibrated identities.
This is not a general chart-level curvature-naturality theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm
open Matrix NormedSpace
namespace SAQG.Quantum

theorem section14UnimodularSPD_congruenceRepresentative (Q : Section14RealMatrix)
    (hQ : Q.PosDef) (hD : Q.det=1) :
    ∃ G : Section14RealMatrix, G.det=1 ∧ Q=G*Gᵀ ∧
      ∀ X Y : Section14RealMatrix,
        section14SPDMetric Q (G*X*Gᵀ) (G*Y*Gᵀ) = (X*Y).trace := by
  have hQsym : Qᵀ=Q := by
    have h := hQ.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨R,d,hR₁,hR₂,hQeq⟩ := section14RealDiagonalization Q hQsym
  have hRD : R.det*Rᵀ.det=1 := by rw [← Matrix.det_mul,hR₂,Matrix.det_one]
  have hRU : IsUnit R := (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one _ hRD)
  have hPosD : (diagonal d).PosDef := by
    have hh := hQ.conjTranspose_mul_mul_same (B:=R) (Matrix.mulVec_injective_of_isUnit hRU)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,hQeq] at hh
    have e : Rᵀ*(R*diagonal d*Rᵀ)*R=diagonal d := by
      calc
        _ = (Rᵀ*R)*diagonal d*(Rᵀ*R) := by noncomm_ring
        _ = _ := by rw [hR₁,one_mul,mul_one]
    rwa [e] at hh
  have hd := Matrix.posDef_diagonal_iff.mp hPosD
  let S := diagonal (fun i => Real.sqrt (d i))
  let G := R*S*Rᵀ
  have hS : S*S=diagonal d := by
    unfold S
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact (pow_two _).symm.trans (Real.sq_sqrt (hd i).le)
  have hT : Gᵀ=G := by
    unfold G
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
    have ht : Sᵀ=S := Matrix.diagonal_transpose _
    rw [ht,Matrix.mul_assoc]
  have hn : Q=G*Gᵀ := by
    rw [hT,hQeq]
    unfold G
    calc
      _ = R*(S*S)*Rᵀ := by rw [hS]
      _ = R*S*(Rᵀ*R)*S*Rᵀ := by rw [hR₁,mul_one]; noncomm_ring
      _ = _ := by noncomm_ring
  have hP : 0<S.det := by
    unfold S
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos (fun i _ => Real.sqrt_pos.2 (hd i))
  have hGD : G.det=S.det := by
    unfold G
    rw [Matrix.det_mul,Matrix.det_mul,mul_right_comm,hRD,one_mul]
  have hSq : G.det^2=1 := by
    have h := congrArg Matrix.det hn
    rw [Matrix.det_mul,Matrix.det_transpose,hD,← pow_two] at h
    exact h.symm
  have h₁ : G.det=1 := by
    rcases sq_eq_one_iff.mp hSq with h|h
    · exact h
    · linarith only [hP,hGD,h]
  refine ⟨G,h₁,hn,fun X Y => ?_⟩
  have hU : IsUnit G.det := by rw [h₁]; exact isUnit_one
  have he := section14SPDMetric_congruence G 1 X Y hU
  rw [mul_one,← hn] at he
  simpa only [section14SPDMetric,inv_one,one_mul] using he

theorem section14CompactExponential_congruenceRepresentative (B : Section14RealMatrix)
    (hB : Bᵀ=B) (hTr : B.trace=0) :
    ∃ G : Matrix Triplet Triplet ℂ, G ∈ Matrix.specialUnitaryGroup Triplet ℂ ∧
      exp (Complex.I • B.map Complex.ofReal)=G*Gᵀ := by
  let R := B.map Complex.ofReal
  let A : Matrix Triplet Triplet ℂ := (Complex.I*(1/2:ℂ)) • R
  let G := exp A
  have hR : R.IsHermitian := by
    change Rᴴ=R
    ext i j
    simp only [R,Matrix.conjTranspose_apply,Matrix.map_apply,Complex.star_def,Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrArg (fun Q : Section14RealMatrix => Q i j) hB)
  have hRot : Rᵀ=R := by
    ext i j
    simp only [R,Matrix.transpose_apply,Matrix.map_apply]
    exact congrArg Complex.ofReal (congrArg (fun Q : Section14RealMatrix => Q i j) hB)
  have hT : R.trace=0 := by
    change (∑ i, ((B i i:ℝ):ℂ))=0
    rw [← Complex.ofReal_sum]
    exact_mod_cast hTr
  have hS : Aᵀ=A := by simp only [A,Matrix.transpose_smul,hRot]
  have hGS : Gᵀ=G := by
    change (exp A)ᵀ=exp A
    have hh := (Matrix.exp_transpose A).symm
    rwa [hS] at hh
  have hsk : Aᴴ=-A := by
    apply skewAdjoint.mem_iff.mp
    apply hR.isSelfAdjoint.smul_mem_skewAdjoint
    simp [skewAdjoint.mem_iff,Complex.star_def,Complex.conj_I]
  have hu : G ∈ Matrix.unitaryGroup Triplet ℂ := by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
    change exp A * (exp A)ᴴ = 1
    have hC : (exp A)ᴴ=exp (-A) := by
      have hh := (Matrix.exp_conjTranspose A).symm
      rwa [hsk] at hh
    have hE : exp (-A)=(exp A)⁻¹ := Matrix.exp_neg A
    rw [hC,hE]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp A))
  have hd : G.det=1 := by
    have hh := exp_I_hermitian_det R hR (1/2) hT
    change (exp A).det=1
    have he : (((1/2:ℝ):ℂ)) = 1/2 := by norm_num
    rw [he] at hh
    exact hh
  use G
  refine ⟨Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hu,hd⟩,?_⟩
  rw [hGS]
  have hA : A+A=Complex.I • R := by
    unfold A
    rw [← add_smul]
    congr 1
    ring
  have hExp : G*G=exp (A+A) := (Matrix.exp_add_of_commute A A (Commute.refl A)).symm
  rw [hExp,hA]

#print axioms section14UnimodularSPD_congruenceRepresentative
#print axioms section14CompactExponential_congruenceRepresentative
end SAQG.Quantum
