import Dynamics.DressedGraphRecoil

/-! Exact dependence of the actual original signed mounting sideband
on its oscillator length. The degree comes from the proved YΓ₀Yᵀ
number-state expansion, rather than an assumed sideband scaling law. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum DressedMountFock
open scoped Matrix
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => ι×Copy
local notation "K" => κ×M
local notation "J" => OctetMountIndex ι

private theorem mounted_ket_off_sector (n m : Occupation J) (h : quanta n≠quanta m) :
    ket n m=0 := by
  have hnm : n≠m := fun e=>h (congrArg quanta e)
  simp [ket,Finsupp.single_apply,hnm,Ne.symm hnm]

theorem physical_mount_coordinate_two_factor_shear_scale
    (V : Matrix M Copy ℝ) (σ : ℝ) (i j : M) (c : Copy) (n : Occupation J)
    (h : quanta n=1 ∨ quanta n=2) :
    physicalMountCoordinate V σ i c (physicalMountCoordinate V σ j c vacuum) n=
      (σ:ℂ)^(quanta n)*physicalMountCoordinate V 1 i c (physicalMountCoordinate V 1 j c vacuum) n := by
  have hn : quanta n≠0 := by rcases h with h|h <;> omega
  have hv : (vacuum : State J) n=0 :=
    mounted_ket_off_sector 0 n (by rw [vacuum_quanta]; exact Ne.symm hn)
  have hv' : (if i=j then (vacuum : State J) else 0) n=0 := by
    split <;> simp [hv]
  simp only [physical_mount_coordinate_product_vacuum,Finsupp.add_apply,Finsupp.smul_apply,
    smul_eq_mul,hv,hv',mul_zero,zero_add,add_zero,Complex.ofReal_one,one_mul,one_pow]
  rcases h with h|h
  · have hp : ket (oneQuantum (i,c)+oneQuantum (j,c)) n=0 :=
      mounted_ket_off_sector _ _ (by rw [doubleQuantum_quanta,h]; decide)
    simp only [hp,mul_zero,add_zero,h,pow_one]
    ring
  · have hi : ket (oneQuantum (i,c)) n=0 :=
      mounted_ket_off_sector _ _ (by rw [oneQuantum_quanta,h]; decide)
    have hj : ket (oneQuantum (j,c)) n=0 :=
      mounted_ket_off_sector _ _ (by rw [oneQuantum_quanta,h]; decide)
    simp only [hi,hj,mul_zero,zero_add,h]

theorem actual_octet_mount_contact_shear_scale (S : SpectralPort ι) (x a b σ : ℝ)
    (i j : M) (n : Occupation J) (h : quanta n=1 ∨ quanta n=2) :
    actualMountContactInSignedFrame S x a b σ i j vacuum n=
      (σ:ℂ)^(quanta n)*actualMountContactInSignedFrame S x a b 1 i j vacuum n := by
  let e : State J →ₗ[ℂ] ℂ := Finsupp.lapply n
  let V := actualDressedOctetPort S x a b
  let U := actualMountBodyFrame S x a b
  change e (actualMountContactInSignedFrame S x a b σ i j vacuum)=
    (σ:ℂ)^(quanta n)*e (actualMountContactInSignedFrame S x a b 1 i j vacuum)
  simp only [actualMountContactInSignedFrame,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,
    map_smul,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp only [physicalMountContact,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    smul_eq_mul,LinearMap.comp_apply,e,Finsupp.lapply_apply]
  calc
    _ = ((U p i:ℂ)*(U q j:ℂ))*
      (∑ c, (σ:ℂ)^(quanta n)*((grading c:ℂ)*
        physicalMountCoordinate V 1 p c (physicalMountCoordinate V 1 q c vacuum) n)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      change (grading c:ℂ)*physicalMountCoordinate V σ p c
        (physicalMountCoordinate V σ q c vacuum) n=_
      rw [physical_mount_coordinate_two_factor_shear_scale V σ p q c n h]
      ring
    _ = _ := by
      rw [←Finset.mul_sum]
      ring

def sectorReferenceMountInertia (Ω : ℝ) : ℝ := 1/(2*Ω)

theorem sector_reference_mount_length (Ω : ℝ) (hΩ : 0<Ω) :
    varianceScale (sectorReferenceMountInertia Ω) Ω=1 := by
  unfold varianceScale sectorReferenceMountInertia
  rw [show 1/(2*(1/(2*Ω))*Ω)=(1:ℝ) by field_simp [hΩ.ne']]
  exact Real.sqrt_one

theorem actual_graph_positive_sector_weight_scales
    (S : SpectralPort ι) (x a b I Ω : ℝ) (hI : 0<I) (hΩ : 0<Ω) (k : κ→ℝ)
    (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) (p : ActualMountSidebandLabel κ ι)
    (h : quanta (actualMountBoundedOccupation p.2)=1 ∨ quanta (actualMountBoundedOccupation p.2)=2) :
    actualMountVacuumSidebandWeight S x a b I Ω k ord p =
      (1/(2*I*Ω))^(quanta (actualMountBoundedOccupation p.2))*
        actualMountVacuumSidebandWeight S x a b (sectorReferenceMountInertia Ω) Ω k ord p := by
  let n := actualMountBoundedOccupation p.2
  let σ := varianceScale I Ω
  have hσ : 0≤σ := Real.sqrt_nonneg _
  have hscaled : actualMountVacuumSideband S x a b I Ω k ord p =
      (σ:ℂ)^(quanta n)*actualMountVacuumSideband S x a b (sectorReferenceMountInertia Ω) Ω k ord p := by
    unfold actualMountVacuumSideband
    rcases hp : p.1.1 with _|_
    · simp only [Bool.false_eq_true,if_false,actualScalarPairSidebandState,Finsupp.smul_apply,smul_eq_mul,
        sector_reference_mount_length Ω hΩ]
      rw [show n=actualMountBoundedOccupation p.2 from rfl,
        actual_octet_mount_contact_shear_scale S x a b σ _ _ _ h]
      unfold σ
      ring
    · simp only [if_true,actualDiracPairSidebandState,Finsupp.smul_apply,smul_eq_mul,
        sector_reference_mount_length Ω hΩ]
      rw [show n=actualMountBoundedOccupation p.2 from rfl,
        actual_octet_mount_contact_shear_scale S x a b σ _ _ _ h]
      unfold σ
      ring
  unfold actualMountVacuumSidebandWeight
  rw [hscaled,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hσ,mul_pow,
    pow_right_comm σ,actual_variance_scale_sq I Ω hI hΩ]

#print axioms physical_mount_coordinate_two_factor_shear_scale
#print axioms actual_octet_mount_contact_shear_scale
#print axioms actual_graph_positive_sector_weight_scales
end SAQG.Full.Dynamics
