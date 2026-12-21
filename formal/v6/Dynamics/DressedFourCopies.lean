import Dynamics.DressedOctetAlignment
import Dynamics.DressedSignedSpectrum

/-! The aligned original octet is exactly four repeated copies of its
genuine signed scalar body and of its original mounting and sign axes. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix Kronecker
set_option maxHeartbeats 1350000

def dressedCopySplit : Copy ≃ Fin 2×Half where
  toFun c := match c with
    | .inl i => (0,i)
    | .inr i => (1,i)
  invFun p := if p.1=0 then .inl p.2 else .inr p.2
  left_inv := by intro s; rcases s with s|s <;> simp
  right_inv := by
    rintro ⟨i,j⟩
    fin_cases i <;> simp

def dressedAmbientSplit (ι : Type*) : ι×Copy ≃ SignedBlockIndex ι×Half :=
  (Equiv.prodCongr (Equiv.refl ι) dressedCopySplit).trans
    (Equiv.prodAssoc ι (Fin 2) Half).symm

theorem dressed_split_incident_grading :
    (G0:Matrix Copy Copy ℝ).submatrix dressedCopySplit.symm dressedCopySplit.symm =
      dressedScalarGrading ⊗ₖ (1:Matrix Half Half ℝ) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases b <;>
    by_cases h : i=j <;>
    simp [dressedCopySplit,G0,grading,dressedScalarGrading,Matrix.submatrix_apply,
      Matrix.diagonal_apply,Matrix.one_apply,Matrix.kronecker_apply,h]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem qblock_single_axis (r : ℝ) :
    qblock r 0 0=r • (1:Matrix Half Half ℝ) := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [qblock,Matrix.one_apply]

theorem actual_aligned_octet_is_four_signed_bodies (S : SpectralPort ι) (r : ℝ) :
    (tensorMass (diagonal S.mass) S.column r 0 0).submatrix
      (dressedAmbientSplit ι).symm (dressedAmbientSplit ι).symm =
        realSignedScalarBody S r ⊗ₖ (1:Matrix Half Half ℝ) := by
  ext ⟨⟨i,a⟩,u⟩ ⟨⟨j,b⟩,v⟩
  fin_cases a <;> fin_cases b <;>
    by_cases h : i=j <;> by_cases hu : u=v <;>
    simp [tensorMass,dressedAmbientSplit,dressedCopySplit,realSignedScalarBody,
      G0,Gr,grading,qblock_single_axis,Matrix.transpose_smul,Matrix.transpose_one,
      Matrix.submatrix_apply,Matrix.diagonal_apply,
      Matrix.one_apply,Matrix.kronecker_apply,Matrix.vecMulVec_apply,h,hu,eq_comm] <;> ring

theorem actual_aligned_octet_is_four_original_incidents (S : SpectralPort ι) :
    (contactEmbed S.column : Matrix (ι×Copy) Copy ℝ).submatrix
      (dressedAmbientSplit ι).symm dressedCopySplit.symm =
        dressedScalarIncident S ⊗ₖ (1:Matrix Half Half ℝ) := by
  ext ⟨⟨i,a⟩,u⟩ ⟨b,v⟩
  fin_cases a <;> fin_cases b <;> by_cases h : u=v <;>
    simp [contactEmbed,dressedAmbientSplit,dressedCopySplit,dressedScalarIncident,
      Matrix.submatrix_apply,Matrix.kronecker_apply,Matrix.one_apply,h]

#print axioms dressed_split_incident_grading
#print axioms actual_aligned_octet_is_four_signed_bodies
#print axioms actual_aligned_octet_is_four_original_incidents
end SAQG.Full.Dynamics
