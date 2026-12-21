import Dynamics.DressedMotionMarkHamiltonian

/-! The proposed mark Hamiltonian of §18.08 has no additional
frequencies. Its zero eigenspace is transmitted; Δ is a genuine
eigenvalue only when a nonzero rejected component exists. The proof
does not assign any gap to the bare support or a different mark. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
open Matrix SAQG.Quantum
open scoped Matrix
namespace SAQG.Full.Dynamics
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "R" => MountedSignedCoordinate
local notation "M" => ι×Copy
local notation "A" => Matrix M M ℝ

theorem actual_driven_mark_spectrum_subset (S : SpectralPort ι) (r : R) (Δ : ℝ) :
    spectrum ℝ (actualDrivenRejectionHamiltonian S r Δ) ⊆ {0,Δ} := by
  intro m hm
  by_contra h
  have hm₀ : m≠0 := by
    intro he
    apply h
    simp [he]
  have hmΔ : m≠Δ := by
    intro he
    apply h
    simp [he]
  let Q := actualMarkComplement S r
  have hQ : Q*Q=Q := (actual_mark_complement_properties S r).2
  let B : A := m • (1:A)-Δ • Q
  have hB0 : B*(1-Q)=m • (1-Q) := by
    change (m • (1:A)-Δ • Q)*(1-Q)=_
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,hQ,sub_self,smul_zero,sub_zero]
  have hB1 : B*Q=(m-Δ) • Q := by
    change (m • (1:A)-Δ • Q)*Q=_
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,hQ,sub_smul]
  let G : A := m⁻¹ • (1-Q)+(m-Δ)⁻¹ • Q
  have hG : B*G=1 := by
    change B*(m⁻¹ • (1-Q)+(m-Δ)⁻¹ • Q)=_
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,hB0,hB1,
      smul_smul,smul_smul,inv_mul_cancel₀ hm₀,inv_mul_cancel₀ (sub_ne_zero.mpr hmΔ),
      one_smul,one_smul,sub_add_cancel]
  let u : Aˣ := ⟨B,G,hG,mul_eq_one_comm.mp hG⟩
  have hBU : IsUnit B := u.isUnit
  rw [spectrum.mem_iff,Algebra.algebraMap_eq_smul_one] at hm
  exact hm hBU

theorem actual_mark_transmitted_rejected_decompose (S : SpectralPort ι) (r : R) (w : M→ℝ) :
    let V := actualSignedMountedPort S r
    w = V *ᵥ (Vᵀ *ᵥ w) + actualMarkComplement S r *ᵥ w ∧
    Vᵀ *ᵥ (actualMarkComplement S r *ᵥ w)=0 := by
  intro V
  have hV : Vᵀ*V=1 := actual_octet_dressed_port_normalized S (r 0) (r 1) (r 2)
  change w=V *ᵥ (Vᵀ *ᵥ w)+((1:A)-V*Vᵀ)*ᵥ w ∧
    Vᵀ *ᵥ (((1:A)-V*Vᵀ)*ᵥ w)=0
  constructor
  · rw [Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec]
    abel
  · rw [Matrix.mulVec_mulVec,Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc Vᵀ V Vᵀ,hV,
      Matrix.one_mul,sub_self,Matrix.zero_mulVec]

#print axioms actual_driven_mark_spectrum_subset
#print axioms actual_mark_transmitted_rejected_decompose
end SAQG.Full.Dynamics
