import Dynamics.DressedMountFock
import Dynamics.DressedOctetReadout

/-! The original unconstrained finite mount (Y=V+q) acting on its
oscillator ground in the signed quadratic contact (Y Γ₀ Yᵗ).
The coefficient operator is derived entrywise from the same measured
V, and its j=0,1,2 number-state amplitudes are exact. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum DressedMountFock
open scoped Matrix
set_option maxHeartbeats 1100000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => (ι×Copy)
abbrev OctetMountIndex (ι : Type*) := (ι×Copy)×Copy

def physicalMountCoordinate (V : Matrix M Copy ℝ) (σ : ℝ) (i : M) (c : Copy) :
    State (OctetMountIndex ι) →ₗ[ℂ] State (OctetMountIndex ι) :=
  (V i c : ℂ) • LinearMap.id+coord σ (i,c)

def physicalMountContact (V : Matrix M Copy ℝ) (σ : ℝ) (i j : M) :
    State (OctetMountIndex ι) →ₗ[ℂ] State (OctetMountIndex ι) :=
  ∑ c : Copy, (grading c : ℂ) •
    (physicalMountCoordinate V σ i c).comp (physicalMountCoordinate V σ j c)

theorem physical_mount_coordinate_product_vacuum
    (V : Matrix M Copy ℝ) (σ : ℝ) (i j : M) (c : Copy) :
    physicalMountCoordinate V σ i c (physicalMountCoordinate V σ j c vacuum)=
      ((V i c:ℂ)*(V j c:ℂ)) • vacuum+
        ((V i c:ℂ)*(σ:ℂ)) • ket (oneQuantum (j,c))+
        ((V j c:ℂ)*(σ:ℂ)) • ket (oneQuantum (i,c))+
        (σ:ℂ)^2 • (((if i=j then (Real.sqrt 2:ℂ) else 1) •
          ket (oneQuantum (i,c)+oneQuantum (j,c)))+(if i=j then vacuum else 0)) := by
  let qi := coord (σ:ℂ) (i,c)
  let qj := coord (σ:ℂ) (j,c)
  let u : ℂ := V i c
  let w : ℂ := V j c
  let o : State (OctetMountIndex ι) := vacuum
  have hExpand : physicalMountCoordinate V σ i c (physicalMountCoordinate V σ j c o)=
      (u*w) • o+u • qj o+w • qi o+qi (qj o) := by
    simp only [physicalMountCoordinate,qi,qj,u,w, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply,LinearMap.map_add,LinearMap.map_smul,smul_add,smul_smul,add_assoc]
    exact congrArg (_ + ·) (add_left_comm _ _ _)
  have hpair : qi (qj o)=(σ:ℂ)^2 •
      (((if i=j then (Real.sqrt 2:ℂ) else 1) • ket (oneQuantum (i,c)+oneQuantum (j,c)))+
        (if i=j then o else 0)) := by
    simpa only [qi,qj,o,Prod.mk.injEq,eq_self,and_true] using
      coordinate_pair_vacuum (σ:ℂ) (i,c) (j,c)
  rw [hExpand,hpair,show qi o=(σ:ℂ) • ket (oneQuantum (i,c)) from coordinate_vacuum _ _,
    show qj o=(σ:ℂ) • ket (oneQuantum (j,c)) from coordinate_vacuum _ _]
  simp only [u,w,o,smul_smul]

theorem literal_loaded_contact_vacuum_sidebands
    (S : SpectralPort ι) (x a b I Ω : ℝ) (i j : M) :
    let V := actualDressedOctetPort S x a b
    let σ := varianceScale I Ω
    physicalMountContact V σ i j vacuum =
      ∑ c : Copy, (grading c : ℂ) •
        (((V i c:ℂ)*(V j c:ℂ)) • vacuum+
          ((V i c:ℂ)*(σ:ℂ)) • ket (oneQuantum (j,c))+
          ((V j c:ℂ)*(σ:ℂ)) • ket (oneQuantum (i,c))+
          (σ:ℂ)^2 • (((if i=j then (Real.sqrt 2:ℂ) else 1) •
            ket (oneQuantum (i,c)+oneQuantum (j,c)))+(if i=j then vacuum else 0))) := by
  intro V σ
  unfold physicalMountContact
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    physical_mount_coordinate_product_vacuum]

theorem literal_loaded_contact_no_higher_sideband
    (S : SpectralPort ι) (x a b I Ω : ℝ) (i j : M)
    (n : Occupation (OctetMountIndex ι)) (hn : 2<quanta n) :
    physicalMountContact (actualDressedOctetPort S x a b) (varianceScale I Ω) i j vacuum n=0 := by
  let ev : State (OctetMountIndex ι) →ₗ[ℂ] ℂ := Finsupp.lapply n
  change ev (physicalMountContact (actualDressedOctetPort S x a b) (varianceScale I Ω) i j vacuum)=0
  rw [literal_loaded_contact_vacuum_sidebands,map_sum]
  apply Finset.sum_eq_zero
  intro c _
  have h0 : (0:Occupation (OctetMountIndex ι))≠n := by
    intro h; rw [←h,vacuum_quanta] at hn; omega
  have hi : oneQuantum (i,c)≠n := by
    intro h; rw [←h,oneQuantum_quanta] at hn; omega
  have hj : oneQuantum (j,c)≠n := by
    intro h; rw [←h,oneQuantum_quanta] at hn; omega
  have hij : oneQuantum (i,c)+oneQuantum (j,c)≠n := by
    intro h; rw [←h,doubleQuantum_quanta] at hn; omega
  have e0 : (vacuum : State (OctetMountIndex ι)) n=0 := by
    simp [vacuum,ket,Finsupp.single_apply,h0,Ne.symm h0]
  have ei : ket (oneQuantum (i,c)) n=0 := by
    simp [ket,Finsupp.single_apply,hi,Ne.symm hi]
  have ej : ket (oneQuantum (j,c)) n=0 := by
    simp [ket,Finsupp.single_apply,hj,Ne.symm hj]
  have eij : ket (oneQuantum (i,c)+oneQuantum (j,c)) n=0 := by
    simp [ket,Finsupp.single_apply,hij,Ne.symm hij]
  dsimp only [ev,Finsupp.lapply_apply]
  by_cases h : i=j
  · simp only [if_pos h,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,e0,ei,ej,eij,
      mul_zero,zero_add,add_zero]
  · simp only [if_neg h,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.zero_apply,smul_eq_mul,
      e0,ei,ej,eij,mul_zero,zero_add,add_zero]

#print axioms physical_mount_coordinate_product_vacuum
#print axioms literal_loaded_contact_vacuum_sidebands
#print axioms literal_loaded_contact_no_higher_sideband
end SAQG.Full.Dynamics
