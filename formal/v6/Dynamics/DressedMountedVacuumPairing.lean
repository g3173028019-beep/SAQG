import Dynamics.DressedFockPairing
import Dynamics.DressedScalarMountGraph

/-! Symmetric real-coordinate mounting and the actual signed-frame
vacuum Parseval identity needed to average the source's held clamp. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum DressedMountFock
open scoped Matrix
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => ι×Copy

theorem physical_mount_coordinate_entry_selfadjoint
    (V : Matrix M Copy ℝ) (σ : ℝ) (i : M) (c : Copy) :
    EntryAdjoint (physicalMountCoordinate V σ i c) (physicalMountCoordinate V σ i c) := by
  intro n m
  have h : ket n m=star (ket m n : ℂ) := by
    simp [ket,Finsupp.single_apply,eq_comm]
  have hq := actual_coordinate_transpose σ (i,c) n m
  simp only [physicalMountCoordinate,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,star_add,star_mul]
  have hv : star (V i c:ℂ)=(V i c:ℂ) := by simp
  rw [h,hq,hv,mul_comm (V i c:ℂ)]

theorem physical_mount_contact_entry_adjoint
    (V : Matrix M Copy ℝ) (σ : ℝ) (i j : M) :
    EntryAdjoint (physicalMountContact V σ i j) (physicalMountContact V σ j i) := by
  intro n m
  let ev_m : State (OctetMountIndex ι) →ₗ[ℂ] ℂ := Finsupp.lapply m
  let ev_n : State (OctetMountIndex ι) →ₗ[ℂ] ℂ := Finsupp.lapply n
  change ev_m (physicalMountContact V σ i j (ket n))=
    star (ev_n (physicalMountContact V σ j i (ket m)))
  simp only [physicalMountContact,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    ev_m,ev_n,Finsupp.lapply_apply,smul_eq_mul,star_sum]
  apply Finset.sum_congr rfl
  intro c _
  let I := physicalMountCoordinate V σ i c
  let J := physicalMountCoordinate V σ j c
  have h := entryAdjoint_comp I I J J
    (physical_mount_coordinate_entry_selfadjoint V σ i c)
    (physical_mount_coordinate_entry_selfadjoint V σ j c) n m
  have hg : star (grading c:ℂ)=(grading c:ℂ) := by cases c <;> simp [grading]
  change (grading c:ℂ)*(I.comp J) (ket n) m=star ((grading c:ℂ)*(J.comp I) (ket m) n)
  rw [h,star_mul,hg,mul_comm (grading c:ℂ)]

private theorem physical_mount_contact_vacuum_swaps
    (V : Matrix M Copy ℝ) (σ : ℝ) (i j : M) :
    physicalMountContact V σ i j vacuum=physicalMountContact V σ j i vacuum := by
  simp only [physicalMountContact,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,physical_mount_coordinate_product_vacuum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : i=j
  · subst j; rfl
  · simp only [if_neg h,if_neg (Ne.symm h),add_zero]
    rw [mul_comm (V i c:ℂ) (V j c),add_comm (oneQuantum (i,c)) (oneQuantum (j,c))]
    congr 1
    abel

theorem actual_signed_mount_contact_entry_adjoint (S : SpectralPort ι) (x a b σ : ℝ)
    (i j : M) : EntryAdjoint (actualMountContactInSignedFrame S x a b σ i j)
      (actualMountContactInSignedFrame S x a b σ j i) := by
  intro n m
  let U := actualMountBodyFrame S x a b
  let V := actualDressedOctetPort S x a b
  let ev_m : State (OctetMountIndex ι) →ₗ[ℂ] ℂ := Finsupp.lapply m
  let ev_n : State (OctetMountIndex ι) →ₗ[ℂ] ℂ := Finsupp.lapply n
  change ev_m (actualMountContactInSignedFrame S x a b σ i j (ket n))=
    star (ev_n (actualMountContactInSignedFrame S x a b σ j i (ket m)))
  simp only [actualMountContactInSignedFrame,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,
    map_smul,ev_m,ev_n,Finsupp.lapply_apply,smul_eq_mul,star_sum]
  change (∑ u, ∑ v, ((U u i:ℂ)*(U v j:ℂ))*physicalMountContact V σ u v (ket n) m)=
    ∑ u, ∑ v, star (((U u j:ℂ)*(U v i:ℂ))*physicalMountContact V σ u v (ket m) n)
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun u v : M => star (((U u j:ℂ)*(U v i:ℂ))*physicalMountContact V σ u v (ket m) n))]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [physical_mount_contact_entry_adjoint V σ u v n m,star_mul,star_mul]
  simp only [Complex.star_def,Complex.conj_ofReal]
  ring

theorem actual_signed_mount_contact_vacuum_is_symmetric (S : SpectralPort ι) (x a b σ : ℝ)
    (i j : M) : actualMountContactInSignedFrame S x a b σ i j vacuum=
      actualMountContactInSignedFrame S x a b σ j i vacuum := by
  let U := actualMountBodyFrame S x a b
  let V := actualDressedOctetPort S x a b
  simp only [actualMountContactInSignedFrame,LinearMap.sum_apply,LinearMap.smul_apply]
  change (∑ u, ∑ v, ((U u i:ℂ)*(U v j:ℂ)) • physicalMountContact V σ u v vacuum)=
    ∑ u, ∑ v, ((U u j:ℂ)*(U v i:ℂ)) • physicalMountContact V σ u v vacuum
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun u v : M => ((U u j:ℂ)*(U v i:ℂ)) • physicalMountContact V σ u v vacuum)]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [mul_comm (U v j:ℂ),physical_mount_contact_vacuum_swaps V σ u v]

theorem actual_signed_mount_vacuum_graph_parseval (S : SpectralPort ι) (x a b σ : ℝ)
    (i j : M) :
    let T := actualMountContactInSignedFrame S x a b σ i j
    let A := actualMountContactInSignedFrame S x a b σ j i
    T (A vacuum) (0:Occupation (OctetMountIndex ι))=
      ((∑ n ∈ (T vacuum).support, ‖T vacuum n‖^2 : ℝ):ℂ) := by
  intro T A
  have h : (A vacuum)=(T vacuum) :=
    actual_signed_mount_contact_vacuum_is_symmetric S x a b σ j i
  rw [←h]
  exact actual_fock_vacuum_adjoint_square A T (actual_signed_mount_contact_entry_adjoint S x a b σ i j)

#print axioms actual_signed_mount_contact_entry_adjoint
#print axioms actual_signed_mount_contact_vacuum_is_symmetric
#print axioms actual_signed_mount_vacuum_graph_parseval
end SAQG.Full.Dynamics
