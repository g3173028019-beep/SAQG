import Dynamics.DressedClassicalMount
import Dynamics.DressedMountMatterGraph
import Dynamics.DressedOctetPortSmooth
import Mathlib.Data.Matrix.Basis

/-! Original mounted Hamiltonian (dressed:act, dressed:real), §18.09.
The canonical equations are derivatives of the same real finite
energy, not an oscillator denominator supplied as a constitutive law. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => (ι×Copy)
local notation "A" => Matrix M Copy ℝ

def mountFrobeniusSq {e f : Type*} [Fintype e] [Fintype f] (Z : Matrix e f ℝ) : ℝ :=
  (Zᵀ*Z).trace

omit [DecidableEq ι] in
theorem mountedFrobenius_trace (X Y : A) :
    mountedFrobenius X Y=(Xᵀ*Y).trace := by
  unfold mountedFrobenius Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  exact Finset.sum_comm

theorem mounted_physical_flux_spring_identity
    {ν : Type*} [Fintype ν] [DecidableEq ν] (U : Matrix ν M ℝ)
    (Y V : A) (Cb : Matrix ν Copy ℝ)
    (hu : Uᵀ*U=1) (hc : U*V=Cb) :
    mountFrobeniusSq (U*Y-Cb)=mountedFrobenius (Y-V) (Y-V) := by
  rw [←hc,←Matrix.mul_sub,mountedFrobenius_trace,mountFrobeniusSq,Matrix.transpose_mul]
  congr 1
  calc
    (Y-V)ᵀ*Uᵀ*(U*(Y-V))=(Y-V)ᵀ*(Uᵀ*U)*(Y-V) := by simp only [Matrix.mul_assoc]
    _=(Y-V)ᵀ*(Y-V) := by rw [hu,Matrix.mul_one]

theorem mounted_original_loaded_flux_hamiltonian
    {β : Type*} [Fintype β] [DecidableEq β] (S : SpectralPort β)
    (μ : M→ℝ) (hμ : ∀ i,0<μ i) (b Y π : A) (I κ E₀ : ℝ) :
    let C := loadedFluxComparison S μ
    let U := loadedFluxIsometry S μ
    let V := dressedFluxRoot S μ*b
    mountedFrobenius π π/(2*I)+(κ/2)*mountFrobeniusSq (U*Y-C*b)+E₀=
      classicalActualMountEnergy I κ E₀ Y π V := by
  intro C U V
  have hv : U*V=C*b := by
    change (C*dressedFluxRootInv S μ)*(dressedFluxRoot S μ*b)=_
    rw [Matrix.mul_assoc,←Matrix.mul_assoc (dressedFluxRootInv S μ),mul_eq_one_comm.mp
      (actual_loaded_flux_root_inv S μ hμ),Matrix.one_mul]
  rw [mounted_physical_flux_spring_identity U Y V (C*b)
    (actual_loaded_flux_isometry S μ hμ) hv]
  rfl

theorem mounted_sheared_mass_has_no_Y_dependence_at_zero (S : SpectralPort ι)
    (x a b : ℝ) (Y Z : A) :
    actualHeldMountMass S x a b Y 0=actualHeldMountMass S x a b Z 0 ∧
      (actualHeldMountMass S x a b Y 0)ᴴ*actualHeldMountMass S x a b Y 0=
      (actualHeldMountMass S x a b Z 0)ᴴ*actualHeldMountMass S x a b Z 0 := by
  simp [actualHeldMountMass]

omit [DecidableEq ι] in
theorem mounted_actual_position_variation (I κ E₀ : ℝ) (Y π V δ : A) :
    HasDerivAt (fun h : ℝ => classicalActualMountEnergy I κ E₀ (Y+h • δ) π V)
      (κ*mountedFrobenius (Y-V) δ) 0 := by
  have hV : HasDerivAt (fun h : ℝ => V-h • δ) (-δ) 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const δ).const_sub V
  have h0 : (fun h : ℝ => classicalActualMountEnergy I κ E₀ Y π (V-h • δ))=
      (fun h : ℝ => classicalActualMountEnergy I κ E₀ (Y+h • δ) π V) := by
    funext h
    unfold classicalActualMountEnergy
    rw [show Y-(V-h • δ)=Y+h • δ-V by abel]
  have hn (X : A) : mountedFrobenius X (-δ)= -mountedFrobenius X δ := by
    simp only [mountedFrobenius,Matrix.neg_apply,mul_neg,Finset.sum_neg_distrib]
  have H := physical_mount_spring_reaction_at_actual_setting I κ E₀ Y π _ 0 (-δ) hV
  rw [h0] at H
  simpa only [zero_smul,sub_zero,hn,mul_neg,neg_mul,neg_neg] using H

private theorem mountedFrobenius_single (X : A) (i : M) (j : Copy) :
    mountedFrobenius X (Matrix.single i j (1:ℝ))=X i j := by
  classical
  simp only [mountedFrobenius,Matrix.single_apply,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

/-- Literal Hamilton equations in each real coordinate of the finite
mounted matrix. Only this spring/kinetic part of H is varied. Positive
shear, dynamical source load and other body terms contribute separately. -/
def actualMountCanonicalTrajectory (I κ E₀ : ℝ) (Y π V : ℝ→A) : Prop :=
  ∀ t i j,
    HasDerivAt (fun u => Y u i j)
      (deriv (fun h : ℝ => classicalActualMountEnergy I κ E₀ (Y t)
        (π t+h • Matrix.single i j (1:ℝ)) (V t)) 0) t ∧
    HasDerivAt (fun u => π u i j)
      (-(deriv (fun h : ℝ => classicalActualMountEnergy I κ E₀
        (Y t+h • Matrix.single i j (1:ℝ)) (π t) (V t)) 0)) t

theorem mounted_canonical_variation_gives_velocity (I κ E₀ : ℝ) (hI : I≠0)
    (Y π V : ℝ→A) (H : actualMountCanonicalTrajectory I κ E₀ Y π V) (t : ℝ)
    (i : M) (j : Copy) :
    HasDerivAt (fun u => Y u i j) (π t i j/I) t ∧
    HasDerivAt (fun u => π u i j) (-κ*(Y t i j-V t i j)) t := by
  have hp := (physical_mount_hamiltonian_momentum_variation I κ E₀ hI (Y t) (π t) (V t)
    (Matrix.single i j (1:ℝ))).deriv
  have hy := (mounted_actual_position_variation I κ E₀ (Y t) (π t) (V t)
    (Matrix.single i j (1:ℝ))).deriv
  obtain ⟨hyt,hpt⟩ := H t i j
  rw [hp,mountedFrobenius_single] at hyt
  rw [hy,mountedFrobenius_single,Matrix.sub_apply,←neg_mul] at hpt
  exact ⟨hyt,hpt⟩

theorem mounted_actual_hamiltonian_gives_acceleration (I κ E₀ : ℝ) (hI : I≠0)
    (Y π V : ℝ→A) (H : actualMountCanonicalTrajectory I κ E₀ Y π V) (t : ℝ)
    (i : M) (j : Copy) :
    I*deriv (deriv (fun u => Y u i j)) t+κ*(Y t i j-V t i j)=0 := by
  have hπ : deriv (fun u => Y u i j)=(fun u => π u i j/I) := by
    funext u
    exact (mounted_canonical_variation_gives_velocity I κ E₀ hI Y π V H u i j).1.deriv
  rw [hπ,((mounted_canonical_variation_gives_velocity I κ E₀ hI Y π V H t i j).2.div_const I).deriv]
  field_simp [hI]
  norm_num

theorem actual_port_scan_tangent_at_signed_setting (S : SpectralPort ι)
    (x a b : ℝ) (dr : Fin 3→ℝ) :
    let V := fun t : ℝ => actualDressedOctetPort S (x+t*dr 0) (a+t*dr 1) (b+t*dr 2)
    HasDerivAt V (deriv V 0) 0 := by
  intro V
  have h : AnalyticAt ℝ V 0 := actual_octet_dressed_port_analytic_in_signed_settings S
    (fun t : ℝ => x+t*dr 0) (fun t : ℝ => a+t*dr 1) (fun t : ℝ => b+t*dr 2) 0
    (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
    (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
    (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
  exact h.differentiableAt.hasDerivAt

#print axioms mounted_physical_flux_spring_identity
#print axioms mounted_original_loaded_flux_hamiltonian
#print axioms mounted_sheared_mass_has_no_Y_dependence_at_zero
#print axioms mounted_actual_position_variation
#print axioms mounted_canonical_variation_gives_velocity
#print axioms mounted_actual_hamiltonian_gives_acceleration
#print axioms actual_port_scan_tangent_at_signed_setting
end SAQG.Full.Dynamics
