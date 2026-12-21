import Quantum.Section14CurvatureGeometry
import Mathlib.Analysis.Matrix.Spectrum

/-! The actual metrics in §14 are invariant under their defining
congruences; the orthogonal frame for the diagonal computation is
obtained from the real spectral theorem, not posited. No statement
about general chart naturality of curvature is used here. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm
open Matrix
namespace SAQG.Quantum

theorem section14SPDMetric_congruence (G Q X Y : Section14RealMatrix)
    (hG : IsUnit G.det) :
    section14SPDMetric (G*Q*Gᵀ) (G*X*Gᵀ) (G*Y*Gᵀ) = section14SPDMetric Q X Y := by
  let T := Gᵀ
  have hG' : G⁻¹*G=1 := Matrix.nonsing_inv_mul _ hG
  have hT : IsUnit T.det := by simpa [T,Matrix.det_transpose] using hG
  have hT' : T*T⁻¹=1 := Matrix.mul_nonsing_inv _ hT
  change section14SPDMetric (G*Q*T) (G*X*T) (G*Y*T) = _
  unfold section14SPDMetric
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  have hc (Z : Section14RealMatrix) :
      T⁻¹*(Q⁻¹*G⁻¹)*(G*Z*T) = T⁻¹*(Q⁻¹*Z)*T := by
    calc
      _ = T⁻¹*Q⁻¹*(G⁻¹*G)*Z*T := by noncomm_ring
      _ = _ := by rw [hG',mul_one]; noncomm_ring
  rw [hc X,hc Y]
  have hh : (T⁻¹*(Q⁻¹*X)*T)*(T⁻¹*(Q⁻¹*Y)*T) = T⁻¹*((Q⁻¹*X)*(Q⁻¹*Y))*T := by
    calc
      _ = T⁻¹*(Q⁻¹*X)*(T*T⁻¹)*(Q⁻¹*Y)*T := by noncomm_ring
      _ = _ := by rw [hT',mul_one]; noncomm_ring
  rw [hh,Matrix.trace_mul_comm (T⁻¹*((Q⁻¹*X)*(Q⁻¹*Y))) T,← mul_assoc,hT',one_mul]

theorem section14CompactFrobenius_congruence (G V W : Matrix Triplet Triplet ℂ)
    (hG : Gᴴ*G=1) :
    (((G*V*Gᵀ)ᴴ)*(G*W*Gᵀ)).trace = (Vᴴ*W).trace := by
  let T := Gᵀ
  have hT : T*Tᴴ=1 := by
    have hh := congrArg Matrix.transpose hG
    simpa only [T,Matrix.transpose_mul,Matrix.transpose_one,
      Matrix.conjTranspose_transpose,Matrix.transpose_conjTranspose] using hh
  change ((G*V*T)ᴴ*(G*W*T)).trace = _
  simp only [Matrix.conjTranspose_mul]
  have hh : (Tᴴ*(Vᴴ*Gᴴ))*(G*W*T) = Tᴴ*(Vᴴ*W)*T := by
    calc
      _ = Tᴴ*Vᴴ*(Gᴴ*G)*W*T := by noncomm_ring
      _ = _ := by rw [hG,mul_one]; noncomm_ring
  rw [hh,Matrix.trace_mul_comm (Tᴴ*(Vᴴ*W)) T,← mul_assoc,hT,one_mul]

theorem section14RealDiagonalization (B : Section14RealMatrix) (hB : Bᵀ=B) :
    ∃ G : Section14RealMatrix, ∃ b : Triplet → ℝ,
      Gᵀ*G=1 ∧ G*Gᵀ=1 ∧ B=G*diagonal b*Gᵀ := by
  have hH : B.IsHermitian := by
    change Bᴴ=B
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
  let U := hH.eigenvectorUnitary
  let G : Section14RealMatrix := U
  have hh : Gᴴ=Gᵀ := Matrix.conjTranspose_eq_transpose_of_trivial G
  have h₁ : Gᴴ*G=1 := Unitary.coe_star_mul_self U
  have h₂ : G*Gᴴ=1 := Unitary.coe_mul_star_self U
  refine ⟨G,hH.eigenvalues,by rwa [hh] at h₁,by rwa [hh] at h₂,?_⟩
  have hD := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id] at hD
  change B = G*diagonal hH.eigenvalues*Gᴴ at hD
  rwa [hh] at hD

#print axioms section14SPDMetric_congruence
#print axioms section14CompactFrobenius_congruence
#print axioms section14RealDiagonalization
end SAQG.Quantum
