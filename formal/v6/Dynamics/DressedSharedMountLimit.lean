import Dynamics.DressedMountedSectorScaling

/-! At the fixed original resolution with one shared actuator, the
two actual nonvacuum oscillator sectors give the exact finite N scaling
law underlying §18.10. The copy sum is over distinct graph labels.
Sublinear ordinary rest work is not claimed without the source premise. -/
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

def originalSharedMountSectorCoefficient
    (S : SpectralPort ι) (x a b Ω : ℝ) (k : κ→ℝ)
    (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) (j : ℕ) : ℝ :=
  let d := actualMountVacuumSidebandGap S x a b k
  let e := actualMountVacuumSidebandEnergy (κ:=κ) (ι:=ι) Ω
  let w := actualMountVacuumSidebandWeight S x a b (sectorReferenceMountInertia Ω) Ω k ord
  2*(∑ p : L, if quanta (actualMountBoundedOccupation p.2)=j then
    w p*e p/(d p*(d p+e p)) else 0)

theorem shared_mount_actual_sector_coefficient_nonnegative
    (S : SpectralPort ι) (x a b Ω : ℝ) (hΩ : 0<Ω) (k : κ→ℝ)
    (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) (j : ℕ) :
    0≤originalSharedMountSectorCoefficient S x a b Ω k ord j := by
  unfold originalSharedMountSectorCoefficient
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro p _
  split
  · have hd : 0<actualMountVacuumSidebandGap S x a b k p :=
      actual_scalar_graph_pair_gap_positive S x a b (k p.1.2.1) p.1.2.2.1 p.1.2.2.2
    have he : 0≤actualMountVacuumSidebandEnergy Ω p := mul_nonneg (Nat.cast_nonneg _) hΩ.le
    apply div_nonneg (mul_nonneg (sq_nonneg _) he)
    exact mul_nonneg hd.le (add_nonneg hd.le he)
  · exact le_rfl

theorem original_shared_mount_two_actual_degrees
    (S : SpectralPort ι) (x a b I Ω : ℝ) (hI : 0<I) (hΩ : 0<Ω) (k : κ→ℝ)
    (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) :
    let d := actualMountVacuumSidebandGap S x a b k
    let e := actualMountVacuumSidebandEnergy (κ:=κ) (ι:=ι) Ω
    let w := actualMountVacuumSidebandWeight S x a b I Ω k ord
    let τ := 1/(2*I*Ω)
    DressedSidebands.staticCost d e w=
      τ*originalSharedMountSectorCoefficient S x a b Ω k ord 1+
        τ^2*originalSharedMountSectorCoefficient S x a b Ω k ord 2 := by
  intro d e w τ
  let w₀ := actualMountVacuumSidebandWeight S x a b (sectorReferenceMountInertia Ω) Ω k ord
  let f := fun j (p : L) => if quanta (actualMountBoundedOccupation p.2)=j then
    w₀ p*e p/(d p*(d p+e p)) else 0
  change 2*(∑ p : L,w p*e p/(d p*(d p+e p)))=
    τ*(2*∑ p : L,f 1 p)+τ^2*(2*∑ p : L,f 2 p)
  calc
    _ = 2*(∑ p : L,(τ*f 1 p+τ^2*f 2 p)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      let n := actualMountBoundedOccupation p.2
      have hN : quanta n≤2 := p.2.2
      have h : quanta n=0 ∨ quanta n=1 ∨ quanta n=2 := by omega
      rcases h with h|h|h
      · have he : e p=0 := by
          change (quanta n:ℝ)*Ω=0
          rw [h,Nat.cast_zero,zero_mul]
        simp [f,he]
      · have hs : w p=τ^(quanta n)*w₀ p :=
          actual_graph_positive_sector_weight_scales S x a b I Ω hI hΩ k ord p (Or.inl h)
        rw [hs,h,pow_one]
        change _=τ*(if quanta n=1 then _ else _)+τ^2*(if quanta n=2 then _ else _)
        norm_num [h] <;> (simp only [div_eq_mul_inv]; ring)
      · have hs : w p=τ^(quanta n)*w₀ p :=
          actual_graph_positive_sector_weight_scales S x a b I Ω hI hΩ k ord p (Or.inr h)
        rw [hs,h]
        change _=τ*(if quanta n=1 then _ else _)+τ^2*(if quanta n=2 then _ else _)
        norm_num [h] <;> (simp only [div_eq_mul_inv]; ring)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [←Finset.mul_sum]
      ring

theorem shared_mount_exact_collective_scaling
    (S : SpectralPort ι) (x a b I₀ Ω r : ℝ) (hI : 0<I₀) (hΩ : 0<Ω) (hr : 0<r)
    (N : ℕ) (hN : (N:ℝ)=r^3) (k : κ→ℝ) (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) :
    let d := actualMountVacuumSidebandGap S x a b k
    let e := actualMountVacuumSidebandEnergy (κ:=κ) (ι:=ι) Ω
    let w := actualMountVacuumSidebandWeight S x a b (I₀*r^2) Ω k ord
    let A := originalSharedMountSectorCoefficient S x a b Ω k ord 1/(2*I₀*Ω)
    let B := originalSharedMountSectorCoefficient S x a b Ω k ord 2/(2*I₀*Ω)^2
    (∑ _ : Fin N, DressedSidebands.staticCost d e w)=A*r+B/r := by
  intro d e w A B
  have hI' : 0<I₀*r^2 := mul_pos hI (sq_pos_of_ne_zero hr.ne')
  have he : DressedSidebands.staticCost d e w=
      (1/(2*(I₀*r^2)*Ω))*originalSharedMountSectorCoefficient S x a b Ω k ord 1+
        (1/(2*(I₀*r^2)*Ω))^2*originalSharedMountSectorCoefficient S x a b Ω k ord 2 :=
    original_shared_mount_two_actual_degrees S x a b (I₀*r^2) Ω hI' hΩ k ord
  rw [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hN]
  unfold A B
  field_simp [hI.ne',hΩ.ne',hr.ne'] <;> ring

theorem shared_mount_exact_collective_linear_cube_root_bound
    (S : SpectralPort ι) (x a b I₀ Ω r : ℝ) (hI : 0<I₀) (hΩ : 0<Ω) (hr : 1≤r)
    (N : ℕ) (hN : (N:ℝ)=r^3) (k : κ→ℝ) (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) :
    let d := actualMountVacuumSidebandGap S x a b k
    let e := actualMountVacuumSidebandEnergy (κ:=κ) (ι:=ι) Ω
    let w := actualMountVacuumSidebandWeight S x a b (I₀*r^2) Ω k ord
    let A := originalSharedMountSectorCoefficient S x a b Ω k ord 1/(2*I₀*Ω)
    let B := originalSharedMountSectorCoefficient S x a b Ω k ord 2/(2*I₀*Ω)^2
    (∑ _ : Fin N, DressedSidebands.staticCost d e w)≤(A+B)*r := by
  intro d e w A B
  have hr' : 0<r := by linarith
  have hB : 0≤B := by
    unfold B
    exact div_nonneg (shared_mount_actual_sector_coefficient_nonnegative S x a b Ω hΩ k ord 2)
      (sq_nonneg _)
  have hm : (∑ _ : Fin N, DressedSidebands.staticCost d e w)=A*r+B/r :=
    shared_mount_exact_collective_scaling S x a b I₀ Ω r hI hΩ hr' N hN k ord
  have hrinv : r⁻¹≤r := (inv_le_one_of_one_le₀ hr).trans hr
  rw [hm,add_mul,div_eq_mul_inv]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hrinv hB)

#print axioms original_shared_mount_two_actual_degrees
#print axioms shared_mount_exact_collective_scaling
#print axioms shared_mount_exact_collective_linear_cube_root_bound
end SAQG.Full.Dynamics
