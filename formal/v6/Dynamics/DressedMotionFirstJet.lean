import Dynamics.DressedOctetPortSmooth
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The source's true zero-signed-load first jet. The signed body
moves infinitesimally by a skew commutator, so no individual pole
branch or differentiable proof-basis gauge is required. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => (ι×Copy)

def measuredMountCompliance (S : SpectralPort ι) : Matrix ι ι ℝ :=
  fun i j => S.column i*S.column j/(S.mass i+S.mass j)

theorem measured_mount_compliance_symmetric (S : SpectralPort ι) :
    (measuredMountCompliance S)ᵀ=measuredMountCompliance S := by
  ext i j
  simp [measuredMountCompliance,Matrix.transpose_apply,add_comm,mul_comm]

theorem measured_mount_compliance_sylvester (S : SpectralPort ι) :
    diagonal S.mass*measuredMountCompliance S+
      measuredMountCompliance S*diagonal S.mass=vecMulVec S.column S.column := by
  ext i j
  simp only [Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,measuredMountCompliance,
    Matrix.vecMulVec_apply]
  field_simp [(add_pos (S.positive i) (S.positive j)).ne'] <;> ring

def actualSignedMountMotion (S : SpectralPort ι) (x a b : ℝ) : Matrix M M ℝ :=
  measuredMountCompliance S ⊗ₖ (Gr x a b*G0)

private theorem mount_G0_transpose : (G0:Matrix Copy Copy ℝ)ᵀ=G0 :=
  Matrix.diagonal_transpose _

private theorem mount_Gr_transpose (x a b : ℝ) : (Gr x a b)ᵀ=Gr x a b := by
  rw [Gr,Matrix.fromBlocks_transpose]
  simp

private theorem mount_Gr_scale (t x a b : ℝ) : Gr (t*x) (t*a) (t*b)=t • Gr x a b := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    fin_cases i <;> fin_cases j <;> simp [Gr,qblock] <;> ring

private theorem mount_kronecker_transpose {a b c d : Type*}
    (A : Matrix a b ℝ) (B : Matrix c d ℝ) : (A ⊗ₖ B)ᵀ=Aᵀ ⊗ₖ Bᵀ := by
  ext ⟨i,u⟩ ⟨j,v⟩
  rfl

theorem actual_signed_mount_motion_skew (S : SpectralPort ι) (x a b : ℝ) :
    (actualSignedMountMotion S x a b)ᵀ= -actualSignedMountMotion S x a b := by
  unfold actualSignedMountMotion
  rw [mount_kronecker_transpose,measured_mount_compliance_symmetric,
    Matrix.transpose_mul,mount_G0_transpose,mount_Gr_transpose,G0_Gr_anticommute]
  rw [show -(Gr x a b*(G0:Matrix Copy Copy ℝ))=
      (-1:ℝ) • (Gr x a b*(G0:Matrix Copy Copy ℝ)) by simp,
    Matrix.kronecker_smul,neg_one_smul]

theorem actual_signed_mount_motion_commutator (S : SpectralPort ι) (x a b : ℝ) :
    let H := diagonal S.mass
    let D₀ := H ⊗ₖ (G0:Matrix Copy Copy ℝ)
    let K := actualSignedMountMotion S x a b
    K*D₀-D₀*K=vecMulVec S.column S.column ⊗ₖ Gr x a b := by
  intro H D₀ K
  let Z := measuredMountCompliance S
  let G := Gr x a b
  have hg : (G0:Matrix Copy Copy ℝ)*G0=1 := by simpa only [pow_two] using (G0_sq (K:=ℝ))
  have hl : (G*G0)*G0=G := by rw [Matrix.mul_assoc,hg,Matrix.mul_one]
  have hr : G0*(G*G0)=-G := by
    rw [←Matrix.mul_assoc,show (G0:Matrix Copy Copy ℝ)*G=-(G*G0) from G0_Gr_anticommute x a b,
      Matrix.neg_mul,hl]
  have h₁ : K*D₀=(Z*H) ⊗ₖ G := by
    change (Z ⊗ₖ (G*G0))*(H ⊗ₖ (G0:Matrix Copy Copy ℝ))=_
    rw [←Matrix.mul_kronecker_mul,hl]
  have h₂ : D₀*K=-((H*Z) ⊗ₖ G) := by
    change (H ⊗ₖ (G0:Matrix Copy Copy ℝ))*(Z ⊗ₖ (G*G0))=_
    rw [←Matrix.mul_kronecker_mul,hr,show -G=(-1:ℝ) • G by simp,
      Matrix.kronecker_smul,neg_one_smul]
  rw [h₁,h₂,sub_neg_eq_add,←Matrix.add_kronecker]
  have hz : H*Z+Z*H=vecMulVec S.column S.column:=measured_mount_compliance_sylvester S
  rw [add_comm (Z*H),hz]

theorem actual_signed_mount_body_zero_jet (S : SpectralPort ι) (x a b : ℝ) :
    let D₀ := (diagonal S.mass) ⊗ₖ (G0:Matrix Copy Copy ℝ)
    let K := actualSignedMountMotion S x a b
    HasDerivAt (fun t => tensorMass (diagonal S.mass) S.column (t*x) (t*a) (t*b))
      (K*D₀-D₀*K) 0 := by
  intro D₀ K
  let W := vecMulVec S.column S.column ⊗ₖ Gr x a b
  have he : (fun t => tensorMass (diagonal S.mass) S.column (t*x) (t*a) (t*b))=
      fun t => D₀+t • W := by
    funext t
    unfold tensorMass D₀ W
    rw [mount_Gr_scale,Matrix.kronecker_smul]
  rw [he,show K*D₀-D₀*K=W from actual_signed_mount_motion_commutator S x a b]
  have hId : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  simpa only [one_smul] using (hId.smul_const W).const_add D₀

#print axioms measured_mount_compliance_sylvester
#print axioms actual_signed_mount_motion_skew
#print axioms actual_signed_mount_body_zero_jet
end SAQG.Full.Dynamics
