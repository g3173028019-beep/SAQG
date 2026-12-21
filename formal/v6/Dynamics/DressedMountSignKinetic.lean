import Dynamics.DressedMotionPortJet
import Dynamics.DressedOctetReadout

/-! Original §18.09, lines 5497–5503. The S of (dressed:mass) can
remove the held left sign from the mass; its time-dependent action
on a differentiable chiral amplitude generates a kinetic term. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 1350000
variable {ν : Type*} [Fintype ν] [DecidableEq ν]
local notation "B" => Matrix ν ν ℂ

def mountedChiralTimeKinetic (ψ : ℝ→B) (t : ℝ) : B :=
  Complex.I • deriv ψ t

theorem mounted_moving_frame_time_kinetic_product
    (Q ψ : ℝ→B) (t : ℝ) (Q' ψ' : B)
    (hQ : HasDerivAt Q Q' t) (hψ : HasDerivAt ψ ψ' t) (hu : (Q t)ᴴ*Q t=1) :
    (Q t)ᴴ*mountedChiralTimeKinetic (fun s => Q s*ψ s) t=
      mountedChiralTimeKinetic ψ t+(Complex.I • ((Q t)ᴴ*Q'))*ψ t := by
  have H := hQ.fun_mul hψ
  rw [mountedChiralTimeKinetic,mountedChiralTimeKinetic,H.deriv,hψ.deriv,Matrix.mul_smul,Matrix.mul_add]
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc (Q t)ᴴ (Q t) ψ',hu,Matrix.one_mul,
    smul_add,Matrix.smul_mul]
  exact add_comm _ _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => (ι×Copy)
local notation "R" => Matrix M M ℝ
local notation "C" => Matrix M M ℂ

private def mountedComplexify : R →L[ℝ] C :=
  ({ toFun := fun A => A.map Complex.ofRealHom
     map_add' := by intro X Y; ext i j; simp
     map_smul' := by intro c A; ext i j; simp [Complex.real_smul] } : R →ₗ[ℝ] C).toContinuousLinearMap

omit [DecidableEq ι] in
private theorem mounted_complexify_adjoint (A : R) :
    (mountedComplexify A)ᴴ=mountedComplexify Aᵀ := by
  ext i j
  change star (Complex.ofReal (A j i))=Complex.ofReal (A j i)
  simp

def actualMountedSignedKineticFrame (S : SpectralPort ι) (x a b : ℝ→ℝ) (t : ℝ) : C :=
  mountedComplexify (actualDressedOctetSign S (x t) (a t) (b t))

theorem actual_mounted_signed_kinetic_frame_unitary (S : SpectralPort ι) (x a b : ℝ→ℝ) (t : ℝ) :
    (actualMountedSignedKineticFrame S x a b t)ᴴ*actualMountedSignedKineticFrame S x a b t=1 := by
  rw [actualMountedSignedKineticFrame,mounted_complexify_adjoint,actual_octet_dressed_sign_transpose]
  change ((actualDressedOctetSign S (x t) (a t) (b t)).map Complex.ofRealHom)*
      ((actualDressedOctetSign S (x t) (a t) (b t)).map Complex.ofRealHom)=1
  rw [←Matrix.map_mul,actual_octet_dressed_sign_square,Matrix.map_one _ (map_zero Complex.ofRealHom) (map_one Complex.ofRealHom)]

theorem original_actual_signed_frame_time_kinetic (S : SpectralPort ι)
    (x a b : ℝ→ℝ) (t : ℝ) (hx : AnalyticAt ℝ x t) (ha : AnalyticAt ℝ a t)
    (hb : AnalyticAt ℝ b t) (ψ : ℝ→C) (hψ : DifferentiableAt ℝ ψ t) :
    let Q := actualMountedSignedKineticFrame S x a b
    (Q t)ᴴ*mountedChiralTimeKinetic (fun s => Q s*ψ s) t=
      mountedChiralTimeKinetic ψ t+(Complex.I • ((Q t)ᴴ*deriv Q t))*ψ t := by
  intro Q
  have hReal := (actual_octet_controls_analytic_in_signed_settings S x a b t hx ha hb).2.1
  have hQ : DifferentiableAt ℝ Q t := mountedComplexify.differentiable.differentiableAt.comp t
    hReal.differentiableAt
  exact mounted_moving_frame_time_kinetic_product Q ψ t _ _ hQ.hasDerivAt hψ.hasDerivAt
    (actual_mounted_signed_kinetic_frame_unitary S x a b t)

private theorem mounted_sign_generator_anticommutes (S : SpectralPort ι) (x a b : ℝ) :
    let Q := actualDressedOctetSign S 0 0 0
    let K := actualSignedMountMotion S x a b
    K*Q=-(Q*K) := by
  intro Q K
  rw [show Q=(1:Matrix ι ι ℝ)⊗ₖ(G0:Matrix Copy Copy ℝ) from actual_mounted_sign_zero_native S]
  unfold K actualSignedMountMotion
  have hg : (G0:Matrix Copy Copy ℝ)*G0=1 := by simpa only [pow_two] using (G0_sq (K:=ℝ))
  have h₁ : (Gr x a b*G0)*(G0:Matrix Copy Copy ℝ)=Gr x a b := by
    rw [Matrix.mul_assoc,hg,Matrix.mul_one]
  have h₂ : G0*(Gr x a b*G0)= -(Gr x a b) := by
    rw [←Matrix.mul_assoc, G0_Gr_anticommute x a b,Matrix.neg_mul,h₁]
  rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,h₁,h₂,
    show -(Gr x a b) = (-1:ℝ) • Gr x a b by simp,Matrix.kronecker_smul,neg_one_smul,neg_neg]

theorem original_actual_signed_frame_origin_connection (S : SpectralPort ι) (x a b : ℝ) :
    let Q := fun t : ℝ => actualDressedOctetSign S (t*x) (t*a) (t*b)
    (Q 0)ᵀ*deriv Q 0=(-2:ℝ) • actualSignedMountMotion S x a b := by
  intro Q
  let K := actualSignedMountMotion S x a b
  have q0 : Q 0=actualDressedOctetSign S 0 0 0 := by simp [Q]
  have hT : (Q 0)ᵀ=Q 0 := by rw [q0]; exact actual_octet_dressed_sign_transpose S 0 0 0
  have hS : Q 0*Q 0=1 := by rw [q0]; exact actual_octet_dressed_sign_square S 0 0 0
  have hAnti : K*Q 0= -(Q 0*K) := by
    rw [q0]
    exact mounted_sign_generator_anticommutes S x a b
  have hD : HasDerivAt Q (mountCommutator K (Q 0)) 0 := (actual_loaded_controls_zero_motion S x a b).2.1
  rw [hD.deriv,mountCommutator,hT,hAnti,Matrix.mul_sub,Matrix.mul_neg,←Matrix.mul_assoc,hS,Matrix.one_mul]
  exact by ext i j; simp [Matrix.smul_apply,sub_eq_add_neg]; ring

omit [DecidableEq ι] in
theorem actual_signed_mount_x_axis_has_nonzero_generator (S : SpectralPort ι) :
    actualSignedMountMotion S 1 0 0 ≠ (0:R) := by
  have hS : ∃ i, S.column i≠0 := by
    by_contra! hn
    simpa [hn] using S.unit
  obtain ⟨i,hi⟩ := hS
  let u : M := (i,Sum.inl (0:Half))
  let v : M := (i,Sum.inr (0:Half))
  have hE : actualSignedMountMotion S 1 0 0 u v= -(S.column i*S.column i/(S.mass i+S.mass i)) := by
    simp [actualSignedMountMotion,measuredMountCompliance,u,v,
      G0,grading,Gr,qblock,Matrix.mul_diagonal]
  intro h
  rw [h,Matrix.zero_apply] at hE
  exact (div_ne_zero (mul_ne_zero hi hi) (add_pos (S.positive i) (S.positive i)).ne')
    (neg_eq_zero.mp hE.symm)

theorem original_actual_signed_frame_kinetic_connection_not_zero (S : SpectralPort ι) :
    let Q := fun t : ℝ => actualDressedOctetSign S t 0 0
    (Q 0)ᵀ*deriv Q 0≠0 := by
  intro Q
  have he : (fun t : ℝ => actualDressedOctetSign S (t*1) (t*0) (t*0))=Q := by
    funext t; simp [Q]
  have h := original_actual_signed_frame_origin_connection S 1 0 0
  change ((fun t : ℝ => actualDressedOctetSign S (t*1) (t*0) (t*0)) 0)ᵀ*
    deriv (fun t : ℝ => actualDressedOctetSign S (t*1) (t*0) (t*0)) 0=
      (-2:ℝ) • actualSignedMountMotion S 1 0 0 at h
  rw [he] at h
  rw [h]
  exact smul_ne_zero (by norm_num : (-2:ℝ)≠0) (actual_signed_mount_x_axis_has_nonzero_generator S)

#print axioms mounted_moving_frame_time_kinetic_product
#print axioms original_actual_signed_frame_time_kinetic
#print axioms original_actual_signed_frame_origin_connection
#print axioms original_actual_signed_frame_kinetic_connection_not_zero
end SAQG.Full.Dynamics
