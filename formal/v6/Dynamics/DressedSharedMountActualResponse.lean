import Dynamics.DressedSharedMountLimit
import Dynamics.DressedMountVacuumConstant
import Dynamics.DressedActualEuclideanSlope

/-! Fixed-resolution identical-copy experiment of §18.10. The desired
zero-quantum signed contact is exactly independent of variance, and the
full actual response differs from N copies of that desired response by
the true one- and two-quantum terms with their exact N exponents. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum DressedMountFock
open scoped Matrix
set_option maxHeartbeats 1450000
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => ι×Copy
local notation "K" => κ×M
local notation "L" => ActualMountSidebandLabel κ ι

theorem original_shared_mount_all_actual_sector_scaling
    (S : SpectralPort ι) (x a b I Ω : ℝ) (hI : 0<I) (hΩ : 0<Ω) (k : κ→ℝ)
    (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) (p : L) :
    actualMountVacuumSidebandWeight S x a b I Ω k ord p=
      (1/(2*I*Ω))^(quanta (actualMountBoundedOccupation p.2))*
        actualMountVacuumSidebandWeight S x a b (sectorReferenceMountInertia Ω) Ω k ord p := by
  by_cases h : quanta (actualMountBoundedOccupation p.2)=0
  · rw [h,pow_zero,one_mul]
    exact original_graph_zero_sector_weight_inertia_independent S x a b I (sectorReferenceMountInertia Ω) Ω k ord p h
  · have h2 : quanta (actualMountBoundedOccupation p.2)≤2 := p.2.2
    exact actual_graph_positive_sector_weight_scales S x a b I Ω hI hΩ k ord p (by omega)

def actualSharedMountPerSectorResponse
    (S : SpectralPort ι) (x a b Ω : ℝ) (k : κ→ℝ)
    (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) (z : ℝ) (j : ℕ) : ℝ :=
  let d := actualMountVacuumSidebandGap S x a b k
  let e := actualMountVacuumSidebandEnergy (κ:=κ) (ι:=ι) Ω
  let w := actualMountVacuumSidebandWeight S x a b (sectorReferenceMountInertia Ω) Ω k ord
  2*(∑ p : L, if quanta (actualMountBoundedOccupation p.2)=j then
    w p*(e p/(d p*(d p+e p))+(d p+e p)⁻¹*(z/((d p+e p)^2+z))) else 0)

theorem original_shared_mount_actual_response_per_copy
    (S : SpectralPort ι) (x a b I Ω z : ℝ) (hI : 0<I) (hΩ : 0<Ω) (hz : 0≤z)
    (k : κ→ℝ) (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) :
    let τ := 1/(2*I*Ω)
    let q := actualSharedMountPerSectorResponse S x a b Ω k ord z
    actualMountSquaredEuclideanInverse S x a b I Ω k ord z=q 0+τ*q 1+τ^2*q 2 := by
  intro τ q
  unfold actualMountSquaredEuclideanInverse
  rw [original_actual_mount_euclidean_response S x a b I Ω hΩ k ord (Real.sqrt z),
    Real.sq_sqrt hz]
  let d := actualMountVacuumSidebandGap S x a b k
  let e := actualMountVacuumSidebandEnergy (κ:=κ) (ι:=ι) Ω
  let w := actualMountVacuumSidebandWeight S x a b I Ω k ord
  let w₀ := actualMountVacuumSidebandWeight S x a b (sectorReferenceMountInertia Ω) Ω k ord
  let f := fun p : L => e p/(d p*(d p+e p))+(d p+e p)⁻¹*(z/((d p+e p)^2+z))
  let sector := fun (j : ℕ) (p : L) =>
    if quanta (actualMountBoundedOccupation p.2)=j then w₀ p*f p else 0
  have hq (j : ℕ) : q j=2*∑ p : L, sector j p := rfl
  change DressedSidebands.liveResponse d e w z=q 0+τ*q 1+τ^2*q 2
  have hLive : DressedSidebands.liveResponse d e w z=2*(∑ p : L, w p*f p) := by
    unfold DressedSidebands.liveResponse DressedSidebands.staticCost f
    rw [←mul_add,←Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    simp only [div_eq_mul_inv]
    ring
  rw [hLive,hq,hq,hq]
  calc
    _ = 2*(∑ p : L, ((sector 0 p+τ*sector 1 p)+τ^2*sector 2 p)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      have h2 : quanta (actualMountBoundedOccupation p.2)≤2 := p.2.2
      have h : quanta (actualMountBoundedOccupation p.2)=0 ∨
          quanta (actualMountBoundedOccupation p.2)=1 ∨
          quanta (actualMountBoundedOccupation p.2)=2 := by omega
      have hp : w p=τ^(quanta (actualMountBoundedOccupation p.2))*w₀ p :=
        original_shared_mount_all_actual_sector_scaling S x a b I Ω hI hΩ k ord p
      rw [hp]
      rcases h with h|h|h <;> simp [sector,h,pow_one,mul_assoc]
    _ = _ := by
      simp only [Finset.sum_add_distrib,←Finset.mul_sum]
      ring

theorem original_shared_mount_actual_collective_response
    (S : SpectralPort ι) (x a b I₀ Ω r z : ℝ)
    (hI : 0<I₀) (hΩ : 0<Ω) (hr : 0<r) (hz : 0≤z)
    (N : ℕ) (hN : (N:ℝ)=r^3) (k : κ→ℝ)
    (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) :
    let q := actualSharedMountPerSectorResponse S x a b Ω k ord z
    (∑ _ : Fin N, actualMountSquaredEuclideanInverse S x a b (I₀*r^2) Ω k ord z)=
       (N:ℝ)*q 0+(q 1/(2*I₀*Ω))*r+(q 2/(2*I₀*Ω)^2)/r := by
  intro q
  have hI' : 0<I₀*r^2 := mul_pos hI (sq_pos_of_ne_zero hr.ne')
  have h := original_shared_mount_actual_response_per_copy S x a b (I₀*r^2) Ω z hI' hΩ hz k ord
  rw [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hN]
  field_simp [hI.ne',hΩ.ne',hr.ne'] <;> ring

#print axioms original_shared_mount_all_actual_sector_scaling
#print axioms original_shared_mount_actual_response_per_copy
#print axioms original_shared_mount_actual_collective_response
end SAQG.Full.Dynamics
