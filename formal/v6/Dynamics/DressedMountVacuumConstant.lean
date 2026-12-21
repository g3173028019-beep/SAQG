import Dynamics.DressedGraphRecoil

/-! In the literal signed mounted contact its vacuum contraction cancels
between the equal ±Γ₀ copies. Hence the j=0 record retains the same
actual mean port, independently of mounting inertia/ground variance. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum DressedMountFock
open scoped Matrix
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => ι×Copy
local notation "K" => κ×M
local notation "J" => OctetMountIndex ι

theorem actual_copy_grading_sum_zero : (∑ c : Copy, (grading c:ℂ))=0 := by
  rw [Fintype.sum_sum_type]
  simp [grading]

private theorem mounted_true_vacuum_coordinate_product (V : Matrix M Copy ℝ) (σ : ℝ)
    (i j : M) (c : Copy) :
    physicalMountCoordinate V σ i c (physicalMountCoordinate V σ j c vacuum) (0:Occupation J)=
      (V i c:ℂ)*(V j c:ℂ)+(if i=j then (σ:ℂ)^2 else 0) := by
  have hv : (vacuum : State J) (0:Occupation J)=1 := by simp [vacuum,ket]
  have hi : oneQuantum (i,c)≠(0:Occupation J) := by
    intro h
    have hf := congrArg quanta h
    rw [oneQuantum_quanta,vacuum_quanta] at hf
    omega
  have hj : oneQuantum (j,c)≠(0:Occupation J) := by
    intro h
    have hf := congrArg quanta h
    rw [oneQuantum_quanta,vacuum_quanta] at hf
    omega
  have hp : oneQuantum (i,c)+oneQuantum (j,c)≠(0:Occupation J) := by
    intro h
    have hf := congrArg quanta h
    rw [doubleQuantum_quanta,vacuum_quanta] at hf
    omega
  have hki : ket (oneQuantum (i,c)) (0:Occupation J)=0 := by
    simp [ket,Finsupp.single_apply,hi,Ne.symm hi]
  have hkj : ket (oneQuantum (j,c)) (0:Occupation J)=0 := by
    simp [ket,Finsupp.single_apply,hj,Ne.symm hj]
  have hkp : ket (oneQuantum (i,c)+oneQuantum (j,c)) (0:Occupation J)=0 := by
    simp [ket,Finsupp.single_apply,hp,Ne.symm hp]
  rw [physical_mount_coordinate_product_vacuum]
  by_cases h : i=j
  · subst j
    simp [Finsupp.add_apply,Finsupp.smul_apply,hv,hki,hkp,smul_eq_mul]
  · simp [Finsupp.add_apply,Finsupp.smul_apply,h,hv,hki,hkj,hkp,smul_eq_mul]

theorem original_signed_mount_vacuum_coefficient_exact
    (V : Matrix M Copy ℝ) (σ : ℝ) (i j : M) :
    physicalMountContact V σ i j vacuum (0:Occupation J)=
      (((V*(G0:Matrix Copy Copy ℝ)*Vᵀ) i j:ℝ):ℂ) := by
  let e : State J →ₗ[ℂ] ℂ := Finsupp.lapply (0:Occupation J)
  change e (physicalMountContact V σ i j vacuum)=_
  simp only [physicalMountContact,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,map_sum,
    map_smul,e,Finsupp.lapply_apply,smul_eq_mul,mounted_true_vacuum_coordinate_product,mul_add,
    Finset.sum_add_distrib,←Finset.sum_mul,actual_copy_grading_sum_zero,zero_mul,add_zero]
  rw [Matrix.mul_apply,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [G0,Matrix.mul_diagonal,Matrix.transpose_apply,Complex.ofReal_mul]
  have hcast : ((grading c:ℝ):ℂ)=(grading c:ℂ) := by cases c <;> simp [grading]
  rw [hcast]
  ring

theorem original_signed_mount_zero_quantum_fixed_port
    (S : SpectralPort ι) (x a b σ τ : ℝ) (i j : M) :
    actualMountContactInSignedFrame S x a b σ i j vacuum (0:Occupation J)=
      actualMountContactInSignedFrame S x a b τ i j vacuum (0:Occupation J) := by
  let e : State J →ₗ[ℂ] ℂ := Finsupp.lapply (0:Occupation J)
  change e (actualMountContactInSignedFrame S x a b σ i j vacuum)=
    e (actualMountContactInSignedFrame S x a b τ i j vacuum)
  simp only [actualMountContactInSignedFrame,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    e,Finsupp.lapply_apply,original_signed_mount_vacuum_coefficient_exact]

theorem actual_occupied_zero_quanta_is_vacuum (n : Occupation J) (h : quanta n=0) :
    n=0 := by
  funext i
  have hle : n i≤quanta n :=
    Finset.single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  change n i=0
  omega

theorem original_graph_zero_sector_weight_inertia_independent
    (S : SpectralPort ι) (x a b I I' Ω : ℝ) (k : κ→ℝ)
    (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) (p : ActualMountSidebandLabel κ ι)
    (h : quanta (actualMountBoundedOccupation p.2)=0) :
    actualMountVacuumSidebandWeight S x a b I Ω k ord p =
      actualMountVacuumSidebandWeight S x a b I' Ω k ord p := by
  have h0 := actual_occupied_zero_quanta_is_vacuum _ h
  unfold actualMountVacuumSidebandWeight actualMountVacuumSideband
  rw [h0]
  by_cases hp : p.1.1=true <;>
    simp only [hp,if_pos,if_neg,actualScalarPairSidebandState,actualDiracPairSidebandState,
      Finsupp.smul_apply,original_signed_mount_zero_quantum_fixed_port S x a b (varianceScale I Ω)
        (varianceScale I' Ω)]

#print axioms actual_copy_grading_sum_zero
#print axioms original_signed_mount_vacuum_coefficient_exact
#print axioms original_graph_zero_sector_weight_inertia_independent
end SAQG.Full.Dynamics
