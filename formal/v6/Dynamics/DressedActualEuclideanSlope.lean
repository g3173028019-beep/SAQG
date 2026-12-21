import Dynamics.DressedActualEuclideanResponse

/-! The original kinetic slope for the genuine finite signed graph is a
one-sided derivative in squared Euclidean frequency z≥0. Its frozen
deficit is attached to that actual physical response. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix
set_option maxHeartbeats 950000
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => ι×Copy
local notation "K" => κ×M
local notation "L" => ActualMountSidebandLabel κ ι

def actualMountSquaredEuclideanInverse (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) (z : ℝ) : ℝ :=
  originalActualEuclideanMountInverse S x a b I Ω k ord (Real.sqrt z)

theorem original_actual_mount_squared_sideband_slope
    (S : SpectralPort ι) (x a b I Ω : ℝ) (hΩ : 0<Ω) (k : κ→ℝ)
    (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) :
    let d := actualMountVacuumSidebandGap S x a b k
    let e := actualMountVacuumSidebandEnergy (κ:=κ) (ι:=ι) Ω
    let w := actualMountVacuumSidebandWeight S x a b I Ω k ord
    HasDerivWithinAt (actualMountSquaredEuclideanInverse S x a b I Ω k ord)
      (DressedSidebands.liveInertia d e w) (Set.Ici 0) 0 := by
  intro d e w
  have hd (p : L) : 0<d p :=
    actual_scalar_graph_pair_gap_positive S x a b (k p.1.2.1) p.1.2.2.1 p.1.2.2.2
  have he (p : L) : 0≤e p := mul_nonneg (Nat.cast_nonneg _) hΩ.le
  apply (DressedSidebands.liveResponse_has_actual_slope d e w hd he).hasDerivWithinAt.congr_of_mem
  · intro z hz
    change originalActualEuclideanMountInverse S x a b I Ω k ord (Real.sqrt z)=_
    rw [original_actual_mount_euclidean_response S x a b I Ω hΩ k ord (Real.sqrt z),
      Real.sq_sqrt hz]
  · exact (le_refl (0:ℝ) : (0:ℝ) ∈ Set.Ici 0)

theorem original_actual_mount_same_graph_frozen_deficit
    (S : SpectralPort ι) (x a b I Ω : ℝ) (hΩ : 0<Ω) (k : κ→ℝ)
    (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) (m : ℝ) (hm : 0<m)
    (hgap : ∀ p : L, m≤actualMountVacuumSidebandGap S x a b k p) :
    let d := actualMountVacuumSidebandGap S x a b k
    let e := actualMountVacuumSidebandEnergy (κ:=κ) (ι:=ι) Ω
    let w := actualMountVacuumSidebandWeight S x a b I Ω k ord
    0≤DressedSidebands.frozenInertia d w-DressedSidebands.liveInertia d e w ∧
    DressedSidebands.frozenInertia d w-DressedSidebands.liveInertia d e w≤
      3*actualMountSquaredEuclideanInverse S x a b I Ω k ord 0/m^2 := by
  intro d e w
  have he (p : L) : 0≤e p := mul_nonneg (Nat.cast_nonneg _) hΩ.le
  have hw (p : L) : 0≤w p := sq_nonneg _
  change _ ∧ _≤3*originalActualEuclideanMountInverse S x a b I Ω k ord (Real.sqrt 0)/m^2
  rw [original_actual_mount_euclidean_response S x a b I Ω hΩ k ord (Real.sqrt 0)]
  have hz : (0:ℝ)^2=0 := by norm_num
  simpa only [Real.sqrt_zero,hz,DressedSidebands.liveResponse,
    zero_div, mul_zero,Finset.sum_const_zero,add_zero] using
    DressedSidebands.original_frozen_inertia_deficit d e w m hm hgap he hw

#print axioms original_actual_mount_squared_sideband_slope
#print axioms original_actual_mount_same_graph_frozen_deficit
end SAQG.Full.Dynamics
