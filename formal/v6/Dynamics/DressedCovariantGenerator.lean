import Dynamics.DressedOctetReadout
import Dynamics.OrderedChiralVertex
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The actual full positive-frame Sylvester generator for a fluctuating
Y, not its signed YΓ₀Yᵗ vertex. At equilibrium this gives the already
checked original matched dressed chiral and scalar insertions. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => ι×Copy

def actualCovariantMountGenerator (S : SpectralPort ι) (x a b : ℝ) (Y : Matrix M Copy ℝ) :
    Matrix M M ℝ :=
  (matrixSquareEquiv _ (actual_dressed_octet_positive_controls S x a b).1).symm (Y*Yᵀ)

theorem actual_covariant_mount_generator_sylvester (S : SpectralPort ι) (x a b : ℝ)
    (Y : Matrix M Copy ℝ) :
    let B := actualDressedOctetMagnitude S x a b
    let A := actualCovariantMountGenerator S x a b Y
    A*B+B*A=Y*Yᵀ := by
  intro B A
  let E := matrixSquareEquiv B (actual_dressed_octet_positive_controls S x a b).1
  have h : E A=Y*Yᵀ := E.apply_symm_apply _
  change matrixSquareSylvester B A=Y*Yᵀ at h
  simpa only [matrixSquareSylvester_apply,add_comm] using h

theorem actual_covariant_mount_generator_symmetric (S : SpectralPort ι) (x a b : ℝ)
    (Y : Matrix M Copy ℝ) :
    (actualCovariantMountGenerator S x a b Y)ᵀ=actualCovariantMountGenerator S x a b Y := by
  let B := actualDressedOctetMagnitude S x a b
  let A := actualCovariantMountGenerator S x a b Y
  have hp : B.PosDef := (actual_dressed_octet_positive_controls S x a b).1
  have hb : Bᵀ=B := by rw [transpose_star_real]; exact hp.isHermitian.eq
  have h : A*B+B*A=Y*Yᵀ := actual_covariant_mount_generator_sylvester S x a b Y
  have h' := congrArg Matrix.transpose h
  simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose,hb] at h'
  change Aᵀ=A
  apply matrixSquareSylvester_injective B hp
  simp only [matrixSquareSylvester_apply,h',add_comm (B*A),h]

private theorem covariant_real_complex_hermitian (A : Matrix M M ℝ) (hA : Aᵀ=A) :
    star (A.map Complex.ofRealHom)=A.map Complex.ofRealHom := by
  ext i j
  have h := congrArg (fun Z : Matrix M M ℝ => Z i j) hA
  change star (Complex.ofReal (A j i))=Complex.ofReal (A i j)
  simpa only [Complex.star_def,Complex.conj_ofReal,Matrix.transpose_apply] using congrArg Complex.ofReal h

theorem actual_covariant_mount_linear_vertex (S : SpectralPort ι) (x a b : ℝ)
    (Y : Matrix M Copy ℝ) :
    let B := (actualDressedOctetMagnitude S x a b).map Complex.ofRealHom
    let A := (actualCovariantMountGenerator S x a b Y).map Complex.ofRealHom
    let P := (Y*Yᵀ).map Complex.ofRealHom
    HasDerivAt (signedVertexMass (Complex.I • A) B) (Complex.I • P) 0 ∧
      HasDerivAt (fun t : ℝ => star (signedVertexMass (Complex.I • A) B t)*
        signedVertexMass (Complex.I • A) B t)
        (Complex.I • (B*P-P*B)) 0 := by
  intro B A P
  let N := actualDressedOctetMagnitude S x a b
  let C := actualCovariantMountGenerator S x a b Y
  have hN : Nᵀ=N := by
    rw [transpose_star_real]
    exact (actual_dressed_octet_positive_controls S x a b).1.isHermitian.eq
  have hA : star A=A :=
    covariant_real_complex_hermitian C (actual_covariant_mount_generator_symmetric S x a b Y)
  have hB : star B=B := covariant_real_complex_hermitian N hN
  have he := congrArg (fun W : Matrix M M ℝ => W.map Complex.ofRealHom)
    (actual_covariant_mount_generator_sylvester S x a b Y)
  have hP : A*B+B*A=P := by
    rw [Matrix.map_add _ (map_add Complex.ofRealHom),Matrix.map_mul,Matrix.map_mul] at he
    simpa only [A,B,P,Matrix.map_mul] using he
  exact two_gap_matrix_vertex_derivatives A B P hA hB hP

theorem actual_covariant_mount_at_equilibrium_matches_original
    (S : SpectralPort ι) (x a b : ℝ) :
    let V := actualDressedOctetPort S x a b
    let B := (actualDressedOctetMagnitude S x a b).map Complex.ofRealHom
    let A := (actualCovariantMountGenerator S x a b V).map Complex.ofRealHom
    HasDerivAt (signedVertexMass (Complex.I • A) B) (Complex.I • (V*Vᵀ).map Complex.ofRealHom) 0 :=
  (actual_covariant_mount_linear_vertex S x a b (actualDressedOctetPort S x a b)).1

#print axioms actual_covariant_mount_generator_sylvester
#print axioms actual_covariant_mount_generator_symmetric
#print axioms actual_covariant_mount_linear_vertex
#print axioms actual_covariant_mount_at_equilibrium_matches_original
end SAQG.Full.Dynamics
