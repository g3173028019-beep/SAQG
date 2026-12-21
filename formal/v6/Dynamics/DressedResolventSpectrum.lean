import Dynamics.DressedSignedSpectrum

/-! The actual off-diagonal resolvent of the signed first-order body
expressed in its own real orthonormal basis. The diagonalizing basis
does not move when the auxiliary frequency varies. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix
set_option maxHeartbeats 1550000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def dressedIncidentInEigenframe (S : SpectralPort ι) (r : ℝ) :
    Matrix (SignedBlockIndex ι) (Fin 2) ℝ :=
  (dressedSignedEigenframe S r)ᵀ*dressedScalarIncident S

theorem dressedIncidentInEigenframe_exact (S : SpectralPort ι) (r : ℝ)
    (i : SignedBlockIndex ι) (a : Fin 2) :
    dressedIncidentInEigenframe S r i a =
      ∑ j, S.column j*dressedSignedEigenframe S r (j,a) i := by
  unfold dressedIncidentInEigenframe
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply,dressedScalarIncident]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single a]
  · simp [mul_comm]
  · intro b _ hb
    simp [hb]
  · simp

private theorem real_mapping_diagonal (m : SignedBlockIndex ι→ℝ) :
    (diagonal m).map Complex.ofRealHom=diagonal (fun j => (m j:ℂ)) := by
  ext i j
  by_cases h : i=j <;> simp [Matrix.map_apply,Matrix.diagonal_apply,h]

private theorem real_mapping_transpose (X : Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ) :
    Xᵀ.map Complex.ofRealHom=(X.map Complex.ofRealHom)ᵀ := rfl

private theorem complex_eigenframe_left (S : SpectralPort ι) (r : ℝ) :
    ((dressedSignedEigenframe S r).map Complex.ofRealHom)ᵀ*
      (dressedSignedEigenframe S r).map Complex.ofRealHom=1 := by
  have h := congrArg (fun X : Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ =>
    X.map Complex.ofRealHom) (dressedSignedEigenframe_left S r)
  simpa [real_mapping_transpose] using h

private theorem complex_eigenframe_right (S : SpectralPort ι) (r : ℝ) :
    (dressedSignedEigenframe S r).map Complex.ofRealHom*
      ((dressedSignedEigenframe S r).map Complex.ofRealHom)ᵀ=1 :=
  mul_eq_one_comm.mp (complex_eigenframe_left S r)

private theorem dressed_shift_in_canonical_eigenframe (S : SpectralPort ι) (k r : ℝ) :
    let U := (dressedSignedEigenframe S r).map Complex.ofRealHom
    physicalDressedSignedShift S k r =
      U*diagonal (fun i => (dressedSignedEigen S r i:ℂ)-Complex.I*Complex.ofReal k)*Uᵀ := by
  intro U
  rw [actual_real_signed_body_shift]
  have he := congrArg (fun X : Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ =>
    X.map Complex.ofRealHom) (dressedSignedSpec_id S r).symm
  have hC : (realSignedScalarBody S r).map Complex.ofRealHom=
      U*diagonal (fun i => (dressedSignedEigen S r i:ℂ))*Uᵀ := by
    simpa [dressedSignedSpec,id,U,real_mapping_transpose,real_mapping_diagonal] using he
  have hSub :
      diagonal (fun i => (dressedSignedEigen S r i:ℂ)-Complex.I*Complex.ofReal k)=
        diagonal (fun i => (dressedSignedEigen S r i:ℂ))-
          (Complex.I*Complex.ofReal k) • (1:Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℂ) := by
    ext i j
    by_cases h : i=j <;>
      simp [Matrix.diagonal_apply,Matrix.one_apply,Matrix.smul_apply,h]
  rw [hC,hSub,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    complex_eigenframe_right S r]

theorem actual_dressed_signed_inverse_eigenframe (S : SpectralPort ι) (k r : ℝ) :
    let U := (dressedSignedEigenframe S r).map Complex.ofRealHom
    (physicalDressedSignedShift S k r)⁻¹=
      U*diagonal (fun i => ((dressedSignedEigen S r i:ℂ)-Complex.I*Complex.ofReal k)⁻¹)*Uᵀ := by
  intro U
  let Z := fun i : SignedBlockIndex ι => (dressedSignedEigen S r i:ℂ)-Complex.I*Complex.ofReal k
  have hn (i : SignedBlockIndex ι) : Z i≠0 := by
    intro h
    have hr := congrArg Complex.re h
    apply actual_real_signed_body_eigen_ne S r i
    simpa [Z,dressedSignedEigen,Complex.sub_re,Complex.mul_re] using hr
  apply Matrix.inv_eq_right_inv
  rw [dressed_shift_in_canonical_eigenframe]
  change (U*diagonal Z*Uᵀ)*(U*diagonal (fun i => (Z i)⁻¹)*Uᵀ)=1
  calc
    _=U*(diagonal Z*(Uᵀ*U)*diagonal (fun i => (Z i)⁻¹))*Uᵀ := by simp only [Matrix.mul_assoc]
    _=1 := by
      rw [complex_eigenframe_left S r,Matrix.mul_one,Matrix.diagonal_mul_diagonal]
      simp [hn]
      exact complex_eigenframe_right S r

theorem actual_dressed_signed_spectrum_cross (S : SpectralPort ι) (k r : ℝ) :
    (∑ j, (dressedIncidentInEigenframe S r j 0)*(dressedIncidentInEigenframe S r j 1)*
      dressedSignedEigen S r j/(dressedSignedEigen S r j^2+k^2)) =
        r*S.T (k^2)/(1+r^2*S.T (k^2)) := by
  rw [←physical_dressed_signed_offdiag_read]
  rw [actual_dressed_signed_inverse_eigenframe]
  let U := (dressedSignedEigenframe S r).map Complex.ofRealHom
  let E := bareOriginalInjection S
  let W := dressedIncidentInEigenframe S r
  let Z := fun j : SignedBlockIndex ι => ((dressedSignedEigen S r j:ℂ)-Complex.I*Complex.ofReal k)⁻¹
  have hE : E=(dressedScalarIncident S).map Complex.ofRealHom := by
    ext i j
    by_cases h : i.2=j <;> simp [E,bareOriginalInjection,dressedScalarIncident,Matrix.map_apply,h]
  have hW : Uᵀ*E=W.map Complex.ofRealHom := by
    rw [hE,←real_mapping_transpose,←Matrix.map_mul]
    rfl
  have hT : Eᵀ*U=(W.map Complex.ofRealHom)ᵀ := by
    rw [←hW,Matrix.transpose_mul,Matrix.transpose_transpose]
  have hProduct :
      Eᵀ*(U*diagonal Z*Uᵀ)*E=(W.map Complex.ofRealHom)ᵀ*diagonal Z*(W.map Complex.ofRealHom) := by
    rw [←hW]
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  change _=((Eᵀ*(U*diagonal Z*Uᵀ)*E) 0 1).re
  rw [hProduct,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,Matrix.map_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hZ : (Z j).re=dressedSignedEigen S r j/(dressedSignedEigen S r j^2+k^2) := by
    simp only [Z,Complex.inv_re,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      zero_mul,one_mul,mul_zero,zero_sub,sub_zero,add_zero,zero_add]
    congr 1
    ring
  simp [Complex.mul_re,hZ]
  ring

#print axioms actual_dressed_signed_inverse_eigenframe
#print axioms actual_dressed_signed_spectrum_cross
end SAQG.Full.Dynamics
