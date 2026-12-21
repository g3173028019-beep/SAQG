import Dynamics.DressedMotionVariance

/-! The actual transverse derivative inner product in the manuscript
common copy frame gives the stated first curvature coefficient. This
is bundle geometry; it does not assign an adiabatic gap or a rejection
energy to the algebraic finite complement. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1150000
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => ι×Copy

theorem mounted_incident_gram_pair (v z : ι→ℝ) :
    (contactEmbed v)ᵀ * contactEmbed z = (∑ i, v i*z i) • (1:Matrix Copy Copy ℝ) := by
  ext c d
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply,contactEmbed,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases h : c=d
  · subst d
    simp only [ite_true,mul_one]
    apply Finset.sum_congr rfl
    intro i _
    have hp (r : Copy) : (if r=c then v i else 0)*(if r=c then z i else 0)=
        if r=c then v i*z i else 0 := by
      by_cases hr : r=c <;> simp [hr]
    simp_rw [hp]
    simp [Finset.sum_ite_eq']
  · simp only [h,ite_false,mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : r=c
    · subst r; simp [h]
    · simp [hr]

private theorem mount_velocity_dot_symmetric (v z : ι→ℝ) :
    ∑ i, z i*v i=∑ i, v i*z i := by simp only [mul_comm]

theorem mounted_native_transverse_gram (S : SpectralPort ι) :
    let V := actualDressedOctetPort S 0 0 0
    let Z := contactEmbed (actualMountVelocityVector S)
    Zᵀ*((1:Matrix M M ℝ)-V*Vᵀ)*Z=actualMountTransverseVariance S • (1:Matrix Copy Copy ℝ) := by
  intro V Z
  let v := actualUnloadedMountVector S
  let z := actualMountVelocityVector S
  let c := actualMountMotionInner S
  have hV : V=contactEmbed v := actual_unloaded_mount_vector S
  have hz : Z=contactEmbed z := rfl
  have hcross : Zᵀ*V=c • (1:Matrix Copy Copy ℝ) := by
    rw [hV,hz,mounted_incident_gram_pair,mount_velocity_dot_symmetric]
    rfl
  have hcross' : Vᵀ*Z=c • (1:Matrix Copy Copy ℝ) := by
    rw [hV,hz,mounted_incident_gram_pair]
    rfl
  have hZ : Zᵀ*Z=(∑ i, z i^2) • (1:Matrix Copy Copy ℝ) := by
    rw [hz,mounted_incident_gram_pair]
    simp only [pow_two]
  have h : Zᵀ*(V*Vᵀ)*Z=(Zᵀ*V)*(Vᵀ*Z) := by simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,h,hcross,hcross',hZ]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,←sub_smul,
    actualMountTransverseVariance,z,c,pow_two]

def actualMountedPortVelocity (S : SpectralPort ι) (x a b : ℝ) : Matrix M Copy ℝ :=
  deriv (fun t => actualDressedOctetPort S (t*x) (t*a) (t*b)) 0

theorem actual_mounted_port_velocity_factor (S : SpectralPort ι) (x a b : ℝ) :
    actualMountedPortVelocity S x a b=
      contactEmbed (actualMountVelocityVector S)*(Gr x a b*(G0:Matrix Copy Copy ℝ)) := by
  rw [actualMountedPortVelocity,(actual_dressed_octet_port_zero_native_derivative S x a b).deriv]
  ext ⟨i,r⟩ c
  let z := actualMountVelocityVector S
  let B := Gr x a b*(G0:Matrix Copy Copy ℝ)
  change z i*B r c=(contactEmbed z*B) (i,r) c
  symm
  rw [Matrix.mul_apply,Finset.sum_eq_single r]
  · simp [contactEmbed]
  · intro j _ hj
    simp [contactEmbed,Ne.symm hj]
  · simp

private theorem mounted_gamma_pair (x a b y c d : ℝ) :
    (Gr x a b*(G0:Matrix Copy Copy ℝ))ᵀ*(Gr y c d*G0)=Gr x a b*Gr y c d := by
  let A := Gr x a b
  let B := Gr y c d
  have hA : Aᵀ=A := by
    simp [A,Gr,Matrix.fromBlocks_transpose]
  have hJ : (G0:Matrix Copy Copy ℝ)ᵀ=G0 := Matrix.diagonal_transpose _
  have hjj : (G0:Matrix Copy Copy ℝ)*G0=1 := by
    simpa only [pow_two] using (G0_sq (K:=ℝ))
  change (A*G0)ᵀ*(B*G0)=A*B
  rw [Matrix.transpose_mul,hA,hJ,show (G0:Matrix Copy Copy ℝ)*A=-(A*G0) from
    G0_Gr_anticommute x a b,Matrix.neg_mul]
  have h : A*G0*(B*G0)=-(A*B) := by
    calc
      _ = A*(G0*B)*G0 := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [show (G0:Matrix Copy Copy ℝ)*B=-(B*G0) from G0_Gr_anticommute y c d,
          Matrix.mul_neg,Matrix.neg_mul]
        simp only [Matrix.mul_assoc,hjj,Matrix.mul_one]
  rw [h,neg_neg]

theorem actual_mounted_origin_transverse_velocity_pair (S : SpectralPort ι)
    (x a b y c d : ℝ) :
    let V := actualDressedOctetPort S 0 0 0
    let X := actualMountedPortVelocity S x a b
    let Y := actualMountedPortVelocity S y c d
    Xᵀ*((1:Matrix M M ℝ)-V*Vᵀ)*Y=
      actualMountTransverseVariance S • (Gr x a b*Gr y c d) := by
  intro V X Y
  let Z := contactEmbed (actualMountVelocityVector S)
  let A := Gr x a b*(G0:Matrix Copy Copy ℝ)
  let B := Gr y c d*(G0:Matrix Copy Copy ℝ)
  have hX : X=Z*A := actual_mounted_port_velocity_factor S x a b
  have hY : Y=Z*B := actual_mounted_port_velocity_factor S y c d
  rw [hX,hY,Matrix.transpose_mul]
  have he : Aᵀ*Zᵀ*((1:Matrix M M ℝ)-V*Vᵀ)*(Z*B)=
      Aᵀ*(Zᵀ*((1:Matrix M M ℝ)-V*Vᵀ)*Z)*B := by simp only [Matrix.mul_assoc]
  rw [he,mounted_native_transverse_gram,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
  congr 1
  exact mounted_gamma_pair x a b y c d

theorem actual_dressed_mount_curvature_at_origin (S : SpectralPort ι) (x a b y c d : ℝ) :
    let V := actualDressedOctetPort S 0 0 0
    let X := actualMountedPortVelocity S x a b
    let Y := actualMountedPortVelocity S y c d
    let Q := (1:Matrix M M ℝ)-V*Vᵀ
    Xᵀ*Q*Y-Yᵀ*Q*X=actualMountTransverseVariance S • (Gr x a b*Gr y c d-Gr y c d*Gr x a b) := by
  intro V X Y Q
  have hxy : Xᵀ*Q*Y=actualMountTransverseVariance S • (Gr x a b*Gr y c d) :=
    actual_mounted_origin_transverse_velocity_pair S x a b y c d
  have hyx : Yᵀ*Q*X=actualMountTransverseVariance S • (Gr y c d*Gr x a b) :=
    actual_mounted_origin_transverse_velocity_pair S y c d x a b
  rw [hxy,hyx,smul_sub]

#print axioms actual_mounted_origin_transverse_velocity_pair
#print axioms actual_dressed_mount_curvature_at_origin
end SAQG.Full.Dynamics
