import Dynamics.DressedMotionJointLoss

/-! Actual proposed driven mark Hamiltonian of §18.08 (lines 5403–08,
5428–31). It constructs a separated band only for this added Hamiltonian,
never for a complement of the isolated support. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Matrix SAQG.Quantum Filter Asymptotics
open scoped Matrix Matrix.Norms.L2Operator Topology
namespace SAQG.Full.Dynamics
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "R" => MountedSignedCoordinate
local notation "M" => ι × Copy

def actualMarkComplement (S : SpectralPort ι) (r : R) : Matrix M M ℝ :=
  let V := actualSignedMountedPort S r
  1-V*Vᵀ

def actualDrivenRejectionHamiltonian (S : SpectralPort ι) (r : R) (Δ : ℝ) : Matrix M M ℝ :=
  Δ • actualMarkComplement S r

theorem actual_mark_complement_properties (S : SpectralPort ι) (r : R) :
    (actualMarkComplement S r)ᵀ=actualMarkComplement S r ∧
    actualMarkComplement S r * actualMarkComplement S r=actualMarkComplement S r := by
  let V := actualSignedMountedPort S r
  have hP := actual_octet_physical_body_projector S (r 0) (r 1) (r 2)
  have h : (V*Vᵀ)*(V*Vᵀ)=V*Vᵀ := hP.2.1
  constructor
  · change ((1:Matrix M M ℝ)-V*Vᵀ)ᵀ=1-V*Vᵀ
    simp only [Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_mul,Matrix.transpose_transpose]
  · change ((1:Matrix M M ℝ)-V*Vᵀ)*((1:Matrix M M ℝ)-V*Vᵀ)=1-V*Vᵀ
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,h]
    abel

theorem actual_driven_rejection_transmitted_kernel (S : SpectralPort ι) (r : R)
    (Δ : ℝ) (hΔ : 0<Δ) (w : M→ℝ) :
    actualDrivenRejectionHamiltonian S r Δ *ᵥ w=0 ↔
      ∃ η : Copy→ℝ, w=actualSignedMountedPort S r *ᵥ η := by
  let V := actualSignedMountedPort S r
  have hV : Vᵀ*V=1 := actual_octet_dressed_port_normalized S (r 0) (r 1) (r 2)
  change (Δ • ((1:Matrix M M ℝ)-V*Vᵀ))*ᵥ w=0 ↔ ∃ η, w=V*ᵥ η
  rw [Matrix.smul_mulVec,smul_eq_zero]
  simp only [hΔ.ne',false_or,Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero,←Matrix.mulVec_mulVec]
  constructor
  · intro h
    exact ⟨Vᵀ*ᵥ w,h⟩
  · rintro ⟨η,rfl⟩
    rw [Matrix.mulVec_mulVec _ Vᵀ V,hV,Matrix.one_mulVec]

theorem actual_driven_rejection_acts_on_rejected_component (S : SpectralPort ι)
    (r : R) (Δ : ℝ) (w : M→ℝ) :
    actualDrivenRejectionHamiltonian S r Δ *ᵥ (actualMarkComplement S r *ᵥ w)=
      Δ • (actualMarkComplement S r *ᵥ w) := by
  rw [actualDrivenRejectionHamiltonian,Matrix.smul_mulVec,Matrix.mulVec_mulVec,
    (actual_mark_complement_properties S r).2]

theorem actual_driven_rejection_energy_equals_probability (S : SpectralPort ι)
    (r : R) (Δ : ℝ) (η : Copy→ℝ) :
    let ψ := actualSignedMountedPort S 0 *ᵥ η
    ψ ⬝ᵥ (actualDrivenRejectionHamiltonian S r Δ *ᵥ ψ)=
      Δ * ∑ i, ((actualJointSuddenRejectionMap S r) *ᵥ η) i ^ 2 := by
  intro ψ
  let Q := actualMarkComplement S r
  have h0 : actualJointSuddenRejectionMap S r *ᵥ η=Q *ᵥ ψ := by
    change (Q*actualSignedMountedPort S 0)*ᵥ η=Q*ᵥ (actualSignedMountedPort S 0*ᵥ η)
    rw [Matrix.mulVec_mulVec]
  have h := actual_mark_complement_properties S r
  have hQ : Qᵀ *ᵥ (Q*ᵥ ψ)=Q*ᵥ ψ := by
    calc
      _ = (Qᵀ*Q)*ᵥ ψ := Matrix.mulVec_mulVec ψ Qᵀ Q
      _ = _ := by
        change ((actualMarkComplement S r)ᵀ*actualMarkComplement S r)*ᵥ ψ=_
        rw [h.1,h.2]
  change ψ ⬝ᵥ ((Δ • Q)*ᵥ ψ)=_
  rw [Matrix.smul_mulVec,dotProduct_smul,h0]
  change Δ*(ψ ⬝ᵥ (Q*ᵥ ψ))=Δ*_
  congr 1
  calc
    _ = ψ ⬝ᵥ (Qᵀ*ᵥ (Q*ᵥ ψ)) := congrArg (fun u => ψ ⬝ᵥ u) hQ.symm
    _ = (Q*ᵥ ψ) ⬝ᵥ (Q*ᵥ ψ) := Matrix.dotProduct_transpose_mulVec Q ψ (Q*ᵥ ψ)
    _ = _ := by simp only [dotProduct,pow_two]

theorem actual_incident_mark_normalized (S : SpectralPort ι)
    (η : Copy→ℝ) (hη : η ⬝ᵥ η=1) :
    ‖(WithLp.toLp 2 (actualSignedMountedPort S 0 *ᵥ η) : EuclideanSpace ℝ M)‖^2=1 := by
  let V := actualSignedMountedPort S 0
  have hV : Vᵀ*V=1 :=
    actual_octet_dressed_port_normalized S ((0:R) 0) ((0:R) 1) ((0:R) 2)
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ i, (V*ᵥ η) i^2)=1
  simp only [pow_two]
  change (V*ᵥ η) ⬝ᵥ (V*ᵥ η)=1
  rw [←Matrix.dotProduct_transpose_mulVec V η (V*ᵥ η),Matrix.mulVec_mulVec,hV,
    Matrix.one_mulVec,hη]

theorem original_actual_joint_sudden_loss_hilbert (S : SpectralPort ι)
    (η : Copy→ℝ) (hη : η ⬝ᵥ η=1) :
    (fun r : R => ‖(WithLp.toLp 2 (actualMarkComplement S r *ᵥ
      (actualSignedMountedPort S 0 *ᵥ η)) : EuclideanSpace ℝ M)‖^2 -
        actualMountTransverseVariance S*‖r‖^2) =O[𝓝 0] (fun r : R=>‖r‖^3) := by
  refine (original_actual_joint_sudden_mark_loss_normalized S η hη).congr_left ?_
  intro r
  have hR : actualMarkComplement S r *ᵥ (actualSignedMountedPort S 0 *ᵥ η)=
      actualJointSuddenRejectionMap S r *ᵥ η := by
    rw [Matrix.mulVec_mulVec] <;> rfl
  rw [hR,EuclideanSpace.real_norm_sq_eq
    (WithLp.toLp 2 (actualJointSuddenRejectionMap S r *ᵥ η) : EuclideanSpace ℝ M)] <;> rfl

#print axioms actual_incident_mark_normalized
#print axioms original_actual_joint_sudden_loss_hilbert
#print axioms actual_mark_complement_properties
#print axioms actual_driven_rejection_transmitted_kernel
#print axioms actual_driven_rejection_acts_on_rejected_component
#print axioms actual_driven_rejection_energy_equals_probability
end SAQG.Full.Dynamics
