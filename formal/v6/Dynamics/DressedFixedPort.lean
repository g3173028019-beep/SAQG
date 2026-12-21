import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! §18 fixed signed column obstruction: saturation of the quadratic
coefficient of the actual load compresses the isometry back into the bare
projection. Only the matrix obstruction is stated here. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem fixed_port_range_of_quadratic_saturation
    (P : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) (hS : P.transpose=P)
    (hP : P*P=P) (hV : V.transpose*V=1) (hC : V.transpose*P*V=1) :
    P*V=V := by
  let W := V-P*V
  have ht : W.transpose=V.transpose-V.transpose*P := by
    simp [W,Matrix.transpose_sub,Matrix.transpose_mul,hS]
  have hw : W.transpose*W=0 := by
    rw [ht]
    change (V.transpose-V.transpose*P)*(V-P*V)=0
    simp only [Matrix.sub_mul,Matrix.mul_sub]
    have hD : V.transpose*P*(P*V)=1 := by
      rw [← Matrix.mul_assoc (V.transpose*P) P V,
        Matrix.mul_assoc V.transpose P P,hP,hC]
    rw [hV,hC,hD]
    have hC' : V.transpose*(P*V)=1 := by simpa only [Matrix.mul_assoc] using hC
    rw [hC']
    simp
  have hw0 : W=0 := by
    ext i j
    have hdiag := congrArg (fun A : Matrix κ κ ℝ => A j j) hw
    change (∑ k, W k j * W k j)=0 at hdiag
    have hpoint := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (W k j))).mp hdiag i (Finset.mem_univ i)
    change W i j=0
    nlinarith
  change V-P*V=0 at hw0
  exact (sub_eq_zero.mp hw0).symm

omit [DecidableEq ι] in

theorem affine_anticommuting_square_commutes
    (D A : Matrix ι ι ℝ) (h : D*A + A*D=0) :
    D * (A*A) = (A*A) * D := by
  have h' : D*A = -(A*D) := eq_neg_of_add_eq_zero_left h
  calc
    D*(A*A) = (D*A)*A := (Matrix.mul_assoc _ _ _).symm
    _ = (- (A*D))*A := by rw [h']
    _ = -(A*(D*A)) := by simp [Matrix.mul_assoc]
    _ = (A*A)*D := by rw [h']; simp [Matrix.mul_assoc]

#print axioms fixed_port_range_of_quadratic_saturation
#print axioms affine_anticommuting_square_commutes
end SAQG.Full.Dynamics
