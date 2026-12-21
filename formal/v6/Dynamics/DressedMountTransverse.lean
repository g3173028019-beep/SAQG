import Dynamics.DressedMountFollowing
import Dynamics.DressedMotionCurvature

/-! The original unavoidable transverse following work, lines
5490–5496. The actual origin velocity is supplied by the measured
body; arbitrary motion along the transmitted copy frame is allowed. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1050000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => (ι×Copy)
local notation "A" => Matrix M Copy ℝ

theorem mounted_free_frame_column_transverse_lower_bound (V X : A)
    (K : Matrix Copy Copy ℝ) (hV : Vᵀ*V=1) (j : Copy) :
    let N := (1:Matrix M M ℝ)-V*Vᵀ
    let W := X+V*K
    (Xᵀ*N*X) j j≤(Wᵀ*W) j j := by
  intro N W
  let T := V*K
  have hS : Nᵀ=N := by simp [N,Matrix.transpose_sub,Matrix.transpose_mul]
  have hN : N*V=0 := by
    unfold N
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hV,Matrix.mul_one,sub_self]
  have hR : N*T=0 := by
    change N*(V*K)=0
    rw [←Matrix.mul_assoc,hN,Matrix.zero_mul]
  have hL : Tᵀ*N=0 := by
    have h := congrArg Matrix.transpose hR
    simpa only [Matrix.transpose_mul,hS,Matrix.transpose_zero] using h
  have hGram : Wᵀ*N*W=Xᵀ*N*X := by
    change (X+T)ᵀ*N*(X+T)=_
    rw [Matrix.transpose_add,Matrix.add_mul,hL,add_zero,Matrix.mul_add,Matrix.mul_assoc Xᵀ N T,
      hR,Matrix.mul_zero,add_zero]
  have hp : Wᵀ*W-Xᵀ*N*X=(Vᵀ*W)ᵀ*(Vᵀ*W) := by
    rw [←hGram,Matrix.transpose_mul,Matrix.transpose_transpose]
    unfold N
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
    simpa only [Matrix.mul_assoc] using
      (sub_sub_cancel (Wᵀ*W) (Wᵀ*(V*(Vᵀ*W))))
  have hdiag := congrArg (fun Z : Matrix Copy Copy ℝ => Z j j) hp
  have hpos : 0≤((Vᵀ*W)ᵀ*(Vᵀ*W)) j j := by
    rw [Matrix.mul_apply]
    apply Finset.sum_nonneg
    intro m _
    rw [Matrix.transpose_apply]
    exact mul_self_nonneg _
  rw [Matrix.sub_apply] at hdiag
  linarith

theorem original_actual_mounted_origin_transverse_inertia (S : SpectralPort ι)
    (I x a b : ℝ) (hI : 0≤I) (K : Matrix Copy Copy ℝ) (j : Copy) :
    let V := actualDressedOctetPort S 0 0 0
    let X := actualMountedPortVelocity S x a b
    let W := X+V*K
    I*actualMountTransverseVariance S*signedNormSq x a b ≤ I*(Wᵀ*W) j j := by
  intro V X W
  have hV : Vᵀ*V=1 := actual_octet_dressed_port_normalized S 0 0 0
  have hG := actual_mounted_origin_transverse_velocity_pair S x a b x a b
  change Xᵀ*((1:Matrix M M ℝ)-V*Vᵀ)*X =
    actualMountTransverseVariance S • (Gr x a b*Gr x a b) at hG
  rw [←pow_two,Gr_sq,smul_smul] at hG
  have hD := congrArg (fun T : Matrix Copy Copy ℝ => T j j) hG
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one] at hD
  have hb := mounted_free_frame_column_transverse_lower_bound V X K hV j
  change (Xᵀ*((1:Matrix M M ℝ)-V*Vᵀ)*X) j j≤(Wᵀ*W) j j at hb
  rw [hD] at hb
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb hI

#print axioms mounted_free_frame_column_transverse_lower_bound
#print axioms original_actual_mounted_origin_transverse_inertia
end SAQG.Full.Dynamics
