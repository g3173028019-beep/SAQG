import Dynamics.DressedCovariantGammaResponse
import Dynamics.DressedCovariantMountAdjoint
import Dynamics.DressedMountedAveragedClamp

/-! The frozen read is the vacuum-distribution average of the original
positive-frame numerator at fixed mounting coordinates. The sum over
oscillator sidebands equals that vacuum expectation by finite-support
Parseval on the actual quadratic graph. -/
noncomputable section
namespace SAQG.Full.Dynamics
open SAQG.Quantum DressedMountFock
set_option maxHeartbeats 1300000
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => (ι×Copy)
local notation "K" => (κ×M)
local notation "Site" => (K⊕K)
local notation "N" => ActualBoundedMountNumber (OctetMountIndex ι)
local notation "Pair" => (Bool×κ×M×M)

theorem actual_covariant_mount_weighted_vacuum_parseval
    (S : SpectralPort ι) (x a b σ : ℝ) (i j : M) (c : ℂ) :
    let A := actualCovariantMountOperator S x a b σ
    ‖c‖^2*(A j i (A i j vacuum) (0:Occupation (OctetMountIndex ι))).re =
      ∑ n : N, ‖(c • A i j vacuum) (actualMountBoundedOccupation n)‖^2 := by
  intro A
  have h := congrArg Complex.re (actual_fock_vacuum_adjoint_square
    (A i j) (A j i) (actual_covariant_mount_operator_entry_adjoint S x a b σ j i))
  simp only [Complex.ofReal_re] at h
  rw [h,original_mount_vacuum_parseval_as_finite_graph (A i j vacuum) (fun n hn =>
    actual_covariant_mount_operator_vacuum_no_higher S x a b σ i j n hn),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finsupp.smul_apply,smul_eq_mul,norm_mul,mul_pow]

def actualCovariantGammaPairScale (S : SpectralPort ι) (x a b : ℝ)
    (k : κ→ℝ) (ord : Site≃Fin (Fintype.card Site)) (p : Pair) : ℂ :=
  let t := p.2.1
  let i := p.2.2.1
  let j := p.2.2.2
  if p.1 then
    let u := actualCovariantDiracSpin S x a b (k t)
    covariantDiracChiralMatrixElement (u (.inl i)) (u (.inr j))*
      actualDiracSeaPhase ord (t,i) (t,j)
  else
    let e := fun p : K => actualCovariantMatterEnergy S x a b (k p.1) p.2
    let r := actualCovariantScalarNormalization S x a b k
    ((e (t,j):ℂ)-(e (t,i):ℂ))*(r (t,i):ℂ)*(r (t,j):ℂ)

def actualCovariantGammaPairVacuumWeight (S : SpectralPort ι) (x a b I Ω : ℝ)
    (k : κ→ℝ) (ord : Site≃Fin (Fintype.card Site)) (p : Pair) : ℝ :=
  let A := actualCovariantMountOperator S x a b (varianceScale I Ω)
  let i := p.2.2.1
  let j := p.2.2.2
  ‖actualCovariantGammaPairScale S x a b k ord p‖^2*
    (A j i (A i j vacuum) (0:Occupation (OctetMountIndex ι))).re

theorem actual_covariant_pair_weight_is_vacuum_average
    (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : Site≃Fin (Fintype.card Site)) (p : Pair) :
    actualCovariantGammaPairVacuumWeight S x a b I Ω k ord p =
      ∑ n : N,actualCovariantGammaWeight S x a b I Ω k ord (p,n) := by
  rcases p with ⟨r,t,i,j⟩
  unfold actualCovariantGammaPairVacuumWeight
  rw [actual_covariant_mount_weighted_vacuum_parseval S x a b (varianceScale I Ω) i j]
  apply Finset.sum_congr rfl
  intro n _
  cases r <;> rfl

def actualCovariantFrozenVacuumAverage (S : SpectralPort ι) (x a b I Ω : ℝ)
    (k : κ→ℝ) (ord : Site≃Fin (Fintype.card Site)) (z : ℝ) : ℝ :=
  2*∑ p : Pair,
    let d := actualCovariantPairGap S x a b (k p.2.1) p.2.2.1 p.2.2.2
    actualCovariantGammaPairVacuumWeight S x a b I Ω k ord p*(d/(d^2+z))

theorem actual_covariant_frozen_read_is_actual_mount_vacuum_average
    (S : SpectralPort ι) (x a b I Ω E₀ : ℝ) (hI : 0<I) (hΩ : 0<Ω) (k : κ→ℝ)
    (ord : Site≃Fin (Fintype.card Site)) (π : κ≃κ) (hπ : ∀ t,k (π t)= -k t)
    (z : ℝ) (hz : 0≤z) :
    covariantMeasuredAmplitudeQuotient (actualCovariantGammaGap S x a b k)
      (actualCovariantFrozenCoefficient S x a b I Ω k ord) z =
      actualCovariantFrozenVacuumAverage S x a b I Ω k ord z := by
  have H := actual_covariant_graph_response_comparison S x a b I Ω E₀ hI hΩ k ord π hπ z hz
  have HF : covariantMeasuredAmplitudeQuotient (actualCovariantGammaGap S x a b k)
      (actualCovariantFrozenCoefficient S x a b I Ω k ord) z =
      DressedCovariance.quotient (actualCovariantGammaGap S x a b k)
        (actualCovariantGammaWeight S x a b I Ω k ord) z := H.2.1
  rw [HF]
  unfold DressedCovariance.quotient actualCovariantFrozenVacuumAverage
  rw [Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [actual_covariant_pair_weight_is_vacuum_average,Finset.sum_mul]
  rfl

#print axioms actual_covariant_mount_weighted_vacuum_parseval
#print axioms actual_covariant_pair_weight_is_vacuum_average
#print axioms actual_covariant_frozen_read_is_actual_mount_vacuum_average
end SAQG.Full.Dynamics
