import Dynamics.DressedScalarBody
import Dynamics.DressedLoadedGram
import Dynamics.DressedSignIntertwiner
import Dynamics.MatrixSqrtLocal

/-! Real spectral functions of the same finite signed body; the original
incident columns are transported through the actual eigenframe, not
chosen by matching a target pole list. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1600000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def dressedSignedEigen (S : SpectralPort ι) (r : ℝ) : SignedBlockIndex ι→ℝ :=
  (actual_real_signed_body_is_hermitian S r).eigenvalues

def dressedSignedEigenframe (S : SpectralPort ι) (r : ℝ) :
    Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ :=
  (actual_real_signed_body_is_hermitian S r).eigenvectorUnitary

theorem dressedSignedEigenframe_left (S : SpectralPort ι) (r : ℝ) :
    (dressedSignedEigenframe S r)ᵀ*dressedSignedEigenframe S r=1 := by
  rw [transpose_star_real]
  exact Unitary.coe_star_mul_self (actual_real_signed_body_is_hermitian S r).eigenvectorUnitary

theorem dressedSignedEigenframe_right (S : SpectralPort ι) (r : ℝ) :
    dressedSignedEigenframe S r*(dressedSignedEigenframe S r)ᵀ=1 :=
  mul_eq_one_comm.mp (dressedSignedEigenframe_left S r)

def dressedSignedSpec (S : SpectralPort ι) (r : ℝ) (f : ℝ→ℝ) :
    Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ :=
  dressedSignedEigenframe S r * diagonal (fun i => f (dressedSignedEigen S r i)) *
    (dressedSignedEigenframe S r)ᵀ

theorem dressedSignedSpec_id (S : SpectralPort ι) (r : ℝ) :
    dressedSignedSpec S r id=realSignedScalarBody S r := by
  symm
  rw [(actual_real_signed_body_is_hermitian S r).spectral_theorem]
  simp [dressedSignedSpec,dressedSignedEigen,dressedSignedEigenframe,
    Unitary.conjStarAlgAut_apply,transpose_star_real,Function.comp_apply]

theorem dressedSignedSpec_one (S : SpectralPort ι) (r : ℝ) :
    dressedSignedSpec S r (fun _ => 1)=1 := by
  rw [dressedSignedSpec,Matrix.diagonal_one,Matrix.mul_one,dressedSignedEigenframe_right]

theorem dressedSignedSpec_transpose (S : SpectralPort ι) (r : ℝ) (f : ℝ→ℝ) :
    (dressedSignedSpec S r f)ᵀ=dressedSignedSpec S r f := by
  simp [dressedSignedSpec,Matrix.transpose_mul,Matrix.mul_assoc]

theorem dressedSignedSpec_add (S : SpectralPort ι) (r : ℝ) (f g : ℝ→ℝ) :
    dressedSignedSpec S r f+dressedSignedSpec S r g=
      dressedSignedSpec S r (fun x => f x+g x) := by
  simp only [dressedSignedSpec,←Matrix.add_mul,←Matrix.mul_add,←Matrix.diagonal_add,Pi.add_apply]

theorem dressedSignedSpec_mul (S : SpectralPort ι) (r : ℝ) (f g : ℝ→ℝ) :
    dressedSignedSpec S r f*dressedSignedSpec S r g=
      dressedSignedSpec S r (fun x => f x*g x) := by
  let U := dressedSignedEigenframe S r
  let F := diagonal (fun i => f (dressedSignedEigen S r i))
  let G := diagonal (fun i => g (dressedSignedEigen S r i))
  change (U*F*Uᵀ)*(U*G*Uᵀ)=
    U*diagonal (fun i => f (dressedSignedEigen S r i)*g (dressedSignedEigen S r i))*Uᵀ
  calc
    _ = U*F*(Uᵀ*U)*G*Uᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [dressedSignedEigenframe_left S r,Matrix.mul_one,Matrix.mul_assoc U,
      Matrix.diagonal_mul_diagonal]

def dressedBodyMagnitude (S : SpectralPort ι) (r : ℝ) :=
  dressedSignedSpec S r fun t => |t|

def dressedBodySign (S : SpectralPort ι) (r : ℝ) :=
  dressedSignedSpec S r fun t => if 0<t then 1 else -1

def dressedBodyGramRoot (S : SpectralPort ι) (r : ℝ) :=
  dressedSignedSpec S r fun t => Real.sqrt (dressedFluxScale S |t|)

theorem actual_dressed_magnitude_square (S : SpectralPort ι) (r : ℝ) :
    dressedBodyMagnitude S r*dressedBodyMagnitude S r=realSignedScalarBody S r*realSignedScalarBody S r := by
  rw [dressedBodyMagnitude,dressedSignedSpec_mul,←dressedSignedSpec_id S r,dressedSignedSpec_mul]
  congr
  funext t
  simp [←pow_two]

theorem actual_dressed_sign_square (S : SpectralPort ι) (r : ℝ) :
    dressedBodySign S r*dressedBodySign S r=1 := by
  rw [dressedBodySign,dressedSignedSpec_mul,←dressedSignedSpec_one S r]
  congr
  funext t
  split_ifs <;> norm_num

theorem actual_dressed_sign_magnitude (S : SpectralPort ι) (r : ℝ) :
    dressedBodySign S r*dressedBodyMagnitude S r=realSignedScalarBody S r := by
  rw [dressedBodySign,dressedBodyMagnitude,dressedSignedSpec_mul,←dressedSignedSpec_id S r]
  congr
  funext t
  by_cases h : 0<t
  · simp [h,abs_of_pos h]
  · simp [h,abs_of_nonpos (le_of_not_gt h)]

theorem actual_dressed_root_sign_commutes (S : SpectralPort ι) (r : ℝ) :
    dressedBodySign S r*dressedBodyGramRoot S r=dressedBodyGramRoot S r*dressedBodySign S r := by
  rw [dressedBodySign,dressedBodyGramRoot,dressedSignedSpec_mul,dressedSignedSpec_mul]
  congr
  funext t
  exact mul_comm _ _

def dressedScalarIncident (S : SpectralPort ι) :
    Matrix (SignedBlockIndex ι) (Fin 2) ℝ :=
  fun q j => if q.2=j then S.column q.1 else 0

def dressedScalarGrading : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal (fun j => if j=0 then 1 else -1)

def actualDressedScalarPort (S : SpectralPort ι) (r : ℝ) :
    Matrix (SignedBlockIndex ι) (Fin 2) ℝ :=
  dressedBodyGramRoot S r *
    sameSignInput (dressedBodySign S r) (dressedScalarIncident S) dressedScalarGrading

theorem actual_dressed_scalar_port_intertwines (S : SpectralPort ι) (r : ℝ) :
    dressedBodySign S r*actualDressedScalarPort S r=
      actualDressedScalarPort S r*dressedScalarGrading := by
  have hJ : dressedScalarGrading*dressedScalarGrading=1 := by
    rw [dressedScalarGrading,Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
    congr 1
    funext j
    split_ifs <;> norm_num
  exact dressedSign_intertwines _ _ _ _ (actual_dressed_sign_square S r) hJ
    (actual_dressed_root_sign_commutes S r)

theorem actual_dressed_scalar_frame_entries (S : SpectralPort ι) (r : ℝ) (i : SignedBlockIndex ι) (j : Fin 2) :
    let t := dressedSignedEigen S r i
    let U := dressedSignedEigenframe S r
    let E0 := Uᵀ*dressedScalarIncident S
    (Uᵀ*actualDressedScalarPort S r) i j =
      if (0<t ↔ j=0) then Real.sqrt (dressedFluxScale S |t|)*E0 i j else 0 := by
  intro t U E0
  have hL : Uᵀ*U=1 := dressedSignedEigenframe_left S r
  have hR : U*Uᵀ=1 := dressedSignedEigenframe_right S r
  have hB : Uᵀ*dressedBodyGramRoot S r=
      diagonal (fun i => Real.sqrt (dressedFluxScale S |dressedSignedEigen S r i|))*Uᵀ := by
    unfold dressedBodyGramRoot dressedSignedSpec
    change Uᵀ*(U*_*Uᵀ)=_
    rw [←Matrix.mul_assoc Uᵀ (U*_),←Matrix.mul_assoc Uᵀ U,hL,Matrix.one_mul]
  have hS : Uᵀ*dressedBodySign S r=
      diagonal (fun i => if 0<dressedSignedEigen S r i then 1 else -1)*Uᵀ := by
    unfold dressedBodySign dressedSignedSpec
    change Uᵀ*(U*_*Uᵀ)=_
    rw [←Matrix.mul_assoc Uᵀ (U*_),←Matrix.mul_assoc Uᵀ U,hL,Matrix.one_mul]
  let E := dressedScalarIncident S
  let J := dressedScalarGrading
  let P := dressedBodySign S r
  let F := diagonal (fun k => Real.sqrt (dressedFluxScale S |dressedSignedEigen S r k|))
  let T := diagonal (fun k => if 0<dressedSignedEigen S r k then (1:ℝ) else -1)
  have hSE : Uᵀ*(P*E*J)=T*E0*J := by
    calc
      _ = (Uᵀ*P)*E*J := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [show Uᵀ*P=T*Uᵀ from hS]
        simp only [Matrix.mul_assoc,E0,E]
  have hb : Uᵀ*sameSignInput P E J=(1/2:ℝ) • (E0+T*E0*J) := by
    unfold sameSignInput
    rw [Matrix.mul_smul,Matrix.mul_add,hSE]
  have hv : Uᵀ*actualDressedScalarPort S r=F*((1/2:ℝ) • (E0+T*E0*J)) := by
    change Uᵀ*(dressedBodyGramRoot S r*sameSignInput P E J)=_
    rw [←Matrix.mul_assoc,show Uᵀ*dressedBodyGramRoot S r=F*Uᵀ from hB,Matrix.mul_assoc,hb]
  rw [hv]
  simp only [F,T,J,dressedScalarGrading,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Matrix.smul_apply,Matrix.add_apply]
  change Real.sqrt (dressedFluxScale S |t|) *
      ((1/2:ℝ)*(E0 i j+(if 0<t then 1 else -1)*E0 i j*(if j=0 then 1 else -1)))=_
  by_cases ht : 0<t <;> by_cases hj : j=0 <;> simp [ht,hj] <;> ring_nf <;> simp

#print axioms dressedSignedSpec_id
#print axioms actual_dressed_sign_magnitude
#print axioms actual_dressed_scalar_port_intertwines
#print axioms actual_dressed_scalar_frame_entries
end SAQG.Full.Dynamics
