import Dynamics.DressedOctetReadout
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The actual held-Y mass polynomial and its scalar graph vertex in
the original signed body's exact orthonormal frame. A fluctuating
Y has no isometry or sign-intertwining hypothesis. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder
set_option maxHeartbeats 1250000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => (ι×Copy)

def actualMountBody (S : SpectralPort ι) (x a b : ℝ) : Matrix M M ℝ :=
  tensorMass (diagonal S.mass) S.column x a b

theorem actual_mount_body_transpose (S : SpectralPort ι) (x a b : ℝ) :
    (actualMountBody S x a b)ᵀ=actualMountBody S x a b := by
  let t := dressedRadialLoad x a b
  have h : (realSignedScalarBody S t)ᵀ=realSignedScalarBody S t := by
    rw [transpose_star_real]
    exact (actual_real_signed_body_is_hermitian S t).eq
  unfold actualMountBody
  rw [←dressedBodyLift_actual S x a b,dressedBodyLift_transpose]
  exact congrArg (dressedBodyLift x a b) h

theorem actual_mount_body_hermitian (S : SpectralPort ι) (x a b : ℝ) :
    (actualMountBody S x a b).IsHermitian := by
  change star (actualMountBody S x a b)=actualMountBody S x a b
  rw [←transpose_star_real,actual_mount_body_transpose]

def actualMountBodyEigenvalue (S : SpectralPort ι) (x a b : ℝ) : M→ℝ :=
  (actual_mount_body_hermitian S x a b).eigenvalues

def actualMountBodyFrame (S : SpectralPort ι) (x a b : ℝ) : Matrix M M ℝ :=
  (actual_mount_body_hermitian S x a b).eigenvectorUnitary

theorem actual_mount_frame_orthogonal (S : SpectralPort ι) (x a b : ℝ) :
    (actualMountBodyFrame S x a b)ᵀ*actualMountBodyFrame S x a b=1 := by
  rw [transpose_star_real]
  exact Unitary.coe_star_mul_self (actual_mount_body_hermitian S x a b).eigenvectorUnitary

theorem actual_mount_body_diagonal (S : SpectralPort ι) (x a b : ℝ) :
    (actualMountBodyFrame S x a b)ᵀ*actualMountBody S x a b*actualMountBodyFrame S x a b =
      diagonal (actualMountBodyEigenvalue S x a b) := by
  rw [transpose_star_real]
  simpa [actualMountBodyFrame,actualMountBodyEigenvalue,Unitary.conjStarAlgAut_apply] using
    (actual_mount_body_hermitian S x a b).conjStarAlgAut_star_eigenvectorUnitary

theorem actual_mount_body_nonsingular (S : SpectralPort ι) (x a b : ℝ) :
    IsUnit (actualMountBody S x a b) := by
  obtain ⟨hp,hs,_,_,_⟩ := actual_dressed_octet_positive_controls S x a b
  change (actualDressedOctetMagnitude S x a b).PosDef at hp
  have h : IsUnit ((actualMountBody S x a b)^2) := by
    change IsUnit ((tensorMass (diagonal S.mass) S.column x a b)^2)
    rw [pow_two,←hs]
    exact hp.isUnit.mul hp.isUnit
  exact (isUnit_pow_iff (by decide : (2:ℕ)≠0)).mp h

theorem actual_mount_body_eigenvalue_ne_zero (S : SpectralPort ι) (x a b : ℝ) (i : M) :
    actualMountBodyEigenvalue S x a b i≠0 := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (actual_mount_body_nonsingular S x a b)
  have hd : (actualMountBody S x a b).det=∏ i, actualMountBodyEigenvalue S x a b i :=
    (actual_mount_body_hermitian S x a b).det_eq_prod_eigenvalues
  intro h0
  exact h.ne_zero (hd.trans (Finset.prod_eq_zero (Finset.mem_univ i) h0))

def actualMountMatterEnergy (S : SpectralPort ι) (x a b k : ℝ) (i : M) : ℝ :=
  Real.sqrt (k^2+actualMountBodyEigenvalue S x a b i^2)

theorem actual_mount_matter_energy_positive (S : SpectralPort ι) (x a b k : ℝ) (i : M) :
    0<actualMountMatterEnergy S x a b k i :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg k)
    (sq_pos_of_ne_zero (actual_mount_body_eigenvalue_ne_zero S x a b i)))

def actualHeldContactMatrix (Y : Matrix M Copy ℝ) : Matrix M M ℝ :=
  Y*(G0:Matrix Copy Copy ℝ)*Yᵀ

theorem actual_held_contact_transpose (Y : Matrix M Copy ℝ) :
    (actualHeldContactMatrix Y)ᵀ=actualHeldContactMatrix Y := by
  unfold actualHeldContactMatrix
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,G0,Matrix.diagonal_transpose,
    Matrix.mul_assoc]

def actualHeldMountMass (S : SpectralPort ι) (x a b : ℝ)
    (Y : Matrix M Copy ℝ) (ε : ℝ) : Matrix M M ℂ :=
  (actualMountBody S x a b).map Complex.ofRealHom+
    (Complex.I*Complex.ofReal ε) • (actualHeldContactMatrix Y).map Complex.ofRealHom

private theorem mounted_real_complex_hermitian (A : Matrix M M ℝ) (hA : Aᵀ=A) :
    (A.map Complex.ofRealHom)ᴴ=A.map Complex.ofRealHom := by
  ext i j
  have h := congrArg (fun Z : Matrix M M ℝ => Z i j) hA
  change star (Complex.ofReal (A j i))=Complex.ofReal (A i j)
  simpa only [Complex.star_def,Complex.conj_ofReal,Matrix.transpose_apply] using congrArg Complex.ofReal h

theorem actual_held_mount_restoring_polynomial (S : SpectralPort ι) (x a b : ℝ)
    (Y : Matrix M Copy ℝ) (ε : ℝ) :
    let D := (actualMountBody S x a b).map Complex.ofRealHom
    let W := (actualHeldContactMatrix Y).map Complex.ofRealHom
    let L := actualHeldMountMass S x a b Y ε
    Lᴴ*L = D^2+(Complex.I*Complex.ofReal ε) • (D*W-W*D)+
      Complex.ofReal (ε^2) • (W*W) := by
  intro D W L
  let z := Complex.I*Complex.ofReal ε
  have hD : Dᴴ=D := mounted_real_complex_hermitian _ (actual_mount_body_transpose S x a b)
  have hW : Wᴴ=W := mounted_real_complex_hermitian _ (actual_held_contact_transpose Y)
  have hz : star z=-z := by simp [z,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
  have hzz : z*z=-Complex.ofReal (ε^2) := by
    unfold z
    push_cast
    linear_combination (Complex.ofReal ε)^2*Complex.I_mul_I
  change (D+z • W)ᴴ*(D+z • W)=_
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,hD,hW,hz]
  change (D+(-z) • W)*(D+z • W)=D^2+z • (D*W-W*D)+Complex.ofReal (ε^2) • (W*W)
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.add_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,neg_mul,hzz,neg_neg,neg_smul,smul_sub,pow_two]
  abel

theorem actual_scalar_vertex_in_original_signed_frame (S : SpectralPort ι) (x a b : ℝ)
    (W : Matrix M M ℝ) (i j : M) :
    let U := actualMountBodyFrame S x a b
    let D := actualMountBody S x a b
    let μ := actualMountBodyEigenvalue S x a b
    (Uᵀ*(D*W-W*D)*U) i j=(μ i-μ j)*(Uᵀ*W*U) i j := by
  intro U D μ
  let A := diagonal μ
  have hl : Uᵀ*U=1 := actual_mount_frame_orthogonal S x a b
  have hr : U*Uᵀ=1 := mul_eq_one_comm.mp hl
  have hd : Uᵀ*D*U=A := actual_mount_body_diagonal S x a b
  have hleft : Uᵀ*D=A*Uᵀ := by
    have h := congrArg (fun Z : Matrix M M ℝ => Z*Uᵀ) hd
    simpa only [Matrix.mul_assoc,hr,Matrix.mul_one] using h
  have hright : D*U=U*A := by
    have h := congrArg (fun Z : Matrix M M ℝ => U*Z) hd
    simpa only [←Matrix.mul_assoc,hr,Matrix.one_mul] using h
  have h₁ : Uᵀ*(D*W)*U=A*(Uᵀ*W*U) := by
    calc
      _ = (Uᵀ*D)*W*U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hleft]; simp only [Matrix.mul_assoc]
  have h₂ : Uᵀ*(W*D)*U=(Uᵀ*W*U)*A := by
    calc
      _ = (Uᵀ*W)*(D*U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hright]; simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub,Matrix.sub_mul,h₁,h₂,Matrix.sub_apply]
  simp only [A,Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

#print axioms actual_mount_body_eigenvalue_ne_zero
#print axioms actual_held_mount_restoring_polynomial
#print axioms actual_scalar_vertex_in_original_signed_frame
end SAQG.Full.Dynamics
