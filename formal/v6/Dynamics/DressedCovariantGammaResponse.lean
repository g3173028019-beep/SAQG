import Dynamics.DressedCovariantGammaHamiltonian
import Dynamics.DressedCovariantDiracCommutator
import Dynamics.DressedCovariantSidebands

/-! Applied §18.11: the actual conjugation commutator and the actual
held positive-frame mass vertex supply the two coefficient lists.
They share the literal finite Fock gamma, not a fitted matrix element. -/
noncomputable section
namespace SAQG.Full.Dynamics
open SAQG.Quantum DressedMountFock
open scoped TensorProduct
set_option maxHeartbeats 1400000
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => (ι×Copy)
local notation "K" => (κ×M)
local notation "Site" => (K⊕K)
local notation "N" => Occupation (OctetMountIndex ι)

def actualCovariantScalarLiveJet (S : SpectralPort ι) (x a b I Ω E₀ : ℝ) (k : κ→ℝ) :
    Module.End ℂ (ScalarMountState κ ι) :=
  covariantConjugationJet (V:=ScalarMountState κ ι) (actualCovariantMountedScalarGenerator S x a b I Ω k)
    (covariantTensorHamiltonian (actualQuadraticMount I Ω E₀)
      (covariantNumberDiagonal (actualCovariantScalarNumberEnergy S x a b k)))

def actualCovariantDiracLiveJet (S : SpectralPort ι) (x a b I Ω E₀ : ℝ) (k : κ→ℝ)
    (ord : Site≃Fin (Fintype.card Site)) : Module.End ℂ (DiracMountState κ ι) :=
  covariantConjugationJet (V:=DiracMountState κ ι) (actualCovariantMountedDiracGenerator S x a b I Ω k ord)
    (covariantTensorHamiltonian (actualQuadraticMount I Ω E₀)
      (covariantNumberDiagonal (actualCovariantDiracNumberEnergy S x a b k)))

theorem actual_covariant_live_scalar_gamma_commutator (S : SpectralPort ι)
    (x a b I Ω E₀ : ℝ) (hI : 0<I) (hΩ : 0<Ω) (k : κ→ℝ)
    (t : κ) (i j : M) (n : N) :
    covariantTensorEntry n (covariantScalarPairOccupation (t,i,j))
      (actualCovariantScalarLiveJet S x a b I Ω E₀ k (vacuum ⊗ₜ[ℂ] vacuum)) =
    (-Complex.I*((actualCovariantPairGap S x a b (k t) i j+(quanta n:ℝ)*Ω:ℝ):ℂ))*
      actualCovariantScalarPairState S x a b I Ω k t i j n := by
  let G := actualCovariantMountedScalarGenerator S x a b I Ω k
  let E := oscillatorEnergy (α:=OctetMountIndex ι) Ω E₀
  let F := actualCovariantScalarNumberEnergy S x a b k
  let m := covariantScalarPairOccupation (t,i,j)
  let H := covariantTensorHamiltonian (covariantNumberDiagonal E) (covariantNumberDiagonal F)
  unfold actualCovariantScalarLiveJet
  rw [covariant_actual_mount_diagonal (A:=OctetMountIndex ι) I Ω E₀ hI hΩ]
  have he := covariant_actual_commutator_entry G E F 0 n 0 m
  change covariantTensorEntry n m (covariantConjugationJet G H (vacuum ⊗ₜ[ℂ] vacuum)) =
    (-Complex.I*((E n+F m-(E 0+F 0):ℝ):ℂ))*
      covariantTensorEntry n m (G (vacuum ⊗ₜ[ℂ] vacuum)) at he
  have hzero : F 0=0 := actual_covariant_scalar_quiet_energy S x a b k
  have hpair : F m=actualCovariantPairGap S x a b (k t) i j :=
    actual_covariant_scalar_pair_energy S x a b k t i j
  have hg : covariantTensorEntry n m (G (vacuum ⊗ₜ[ℂ] vacuum)) =
      actualCovariantScalarPairState S x a b I Ω k t i j n :=
    actual_covariant_scalar_gamma_is_tensor_entry S x a b I Ω k t i j n
  have hGap : E n-E 0=(quanta n:ℝ)*Ω := actual_covariant_mount_excitation Ω E₀ n
  rw [hzero,hpair,hg,show E n+actualCovariantPairGap S x a b (k t) i j-(E 0+0) =
    actualCovariantPairGap S x a b (k t) i j+(quanta n:ℝ)*Ω by linarith only [hGap]] at he
  exact he

theorem actual_covariant_live_dirac_gamma_commutator (S : SpectralPort ι)
    (x a b I Ω E₀ : ℝ) (hI : 0<I) (hΩ : 0<Ω) (k : κ→ℝ)
    (ord : Site≃Fin (Fintype.card Site)) (π : κ≃κ) (hπ : ∀ t,k (π t)= -k t)
    (t : κ) (i j : M) (n : N) :
    covariantTensorEntry n (covariantDiracPairOccupation (t,i,j))
      (actualCovariantDiracLiveJet S x a b I Ω E₀ k ord
        (vacuum ⊗ₜ[ℂ] DressedFiniteSea.ket (DressedFiniteSea.quiet K))) =
    (-Complex.I*((actualCovariantPairGap S x a b (k t) i j+(quanta n:ℝ)*Ω:ℝ):ℂ))*
      actualCovariantDiracPairState S x a b I Ω k ord t i j n := by
  let G := actualCovariantMountedDiracGenerator S x a b I Ω k ord
  let E := oscillatorEnergy (α:=OctetMountIndex ι) Ω E₀
  let F := actualCovariantDiracNumberEnergy S x a b k
  let m := covariantDiracPairOccupation (t,i,j)
  let m₀ := DressedFiniteSea.quiet K
  let H := covariantTensorHamiltonian (covariantNumberDiagonal E) (covariantNumberDiagonal F)
  let v₀ := (vacuum : State (OctetMountIndex ι)) ⊗ₜ[ℂ] DressedFiniteSea.ket m₀
  unfold actualCovariantDiracLiveJet
  rw [covariant_actual_mount_diagonal (A:=OctetMountIndex ι) I Ω E₀ hI hΩ]
  have he := covariant_actual_commutator_entry G E F 0 n m₀ m
  change covariantTensorEntry n m (covariantConjugationJet G H v₀) =
    (-Complex.I*((E n+F m-(E 0+F m₀):ℝ):ℂ))*covariantTensorEntry n m (G v₀) at he
  have hzero : F m₀=0 := actual_covariant_dirac_quiet_energy S x a b k
  have hpair : F m=actualCovariantPairGap S x a b (k t) i j :=
    actual_covariant_dirac_pair_energy S x a b k t i j
  have hg : covariantTensorEntry n m (G v₀)=actualCovariantDiracPairState S x a b I Ω k ord t i j n :=
    actual_covariant_dirac_gamma_is_tensor_entry S x a b I Ω k ord π hπ t i j n
  have hGap : E n-E 0=(quanta n:ℝ)*Ω := actual_covariant_mount_excitation Ω E₀ n
  rw [hzero,hpair,hg,show E n+actualCovariantPairGap S x a b (k t) i j-(E 0+0) =
    actualCovariantPairGap S x a b (k t) i j+(quanta n:ℝ)*Ω by linarith only [hGap]] at he
  exact he

def actualCovariantFrozenScalarPairState (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (t : κ) (i j : M) : State (OctetMountIndex ι) :=
  let r := actualCovariantScalarNormalization S x a b k
  let μ := actualCovariantBodyMass S x a b
  (Complex.I*((μ i:ℂ)^2-(μ j:ℂ)^2)*(r (t,i):ℂ)*(r (t,j):ℂ)) •
    actualCovariantMountOperator S x a b (varianceScale I Ω) i j vacuum

def actualCovariantFrozenCoefficient (S : SpectralPort ι) (x a b I Ω : ℝ)
    (k : κ→ℝ) (ord : Site≃Fin (Fintype.card Site)) (p : ActualMountSidebandLabel κ ι) : ℂ :=
  if p.1.1 then
    actualCovariantFrozenDiracPairState S x a b I Ω k ord p.1.2.1 p.1.2.2.1 p.1.2.2.2
      (actualMountBoundedOccupation p.2)
  else
    actualCovariantFrozenScalarPairState S x a b I Ω k p.1.2.1 p.1.2.2.1 p.1.2.2.2
      (actualMountBoundedOccupation p.2)

def actualCovariantLiveCoefficient (S : SpectralPort ι) (x a b I Ω E₀ : ℝ)
    (k : κ→ℝ) (ord : Site≃Fin (Fintype.card Site)) (p : ActualMountSidebandLabel κ ι) : ℂ :=
  if p.1.1 then
    covariantTensorEntry (actualMountBoundedOccupation p.2) (covariantDiracPairOccupation p.1.2)
      (actualCovariantDiracLiveJet S x a b I Ω E₀ k ord
        (vacuum ⊗ₜ[ℂ] DressedFiniteSea.ket (DressedFiniteSea.quiet K)))
  else
    covariantTensorEntry (actualMountBoundedOccupation p.2) (covariantScalarPairOccupation p.1.2)
      (actualCovariantScalarLiveJet S x a b I Ω E₀ k (vacuum ⊗ₜ[ℂ] vacuum))

theorem actual_covariant_frozen_coefficient_gap_gamma (S : SpectralPort ι)
    (x a b I Ω : ℝ) (k : κ→ℝ) (ord : Site≃Fin (Fintype.card Site)) (p : ActualMountSidebandLabel κ ι) :
    actualCovariantFrozenCoefficient S x a b I Ω k ord p =
      (-Complex.I*(actualCovariantGammaGap S x a b k p:ℂ))*actualCovariantGamma S x a b I Ω k ord p := by
  unfold actualCovariantFrozenCoefficient actualCovariantGamma
  by_cases h : p.1.1=true
  · simp only [ite_eq_left h,actualCovariantGammaGap,actualCovariantPairGap,Complex.ofReal_add]
    have H := congrArg (fun v : State (OctetMountIndex ι) => v (actualMountBoundedOccupation p.2))
      (actual_covariant_frozen_dirac_gamma_commutator S x a b I Ω k ord p.1.2.1 p.1.2.2.1 p.1.2.2.2)
    simpa only [Finsupp.smul_apply,smul_eq_mul] using H.symm
  · simp only [ite_eq_right h,actualCovariantGammaGap,actualCovariantPairGap,Complex.ofReal_add]
    have H := congrArg (fun v : State (OctetMountIndex ι) => v (actualMountBoundedOccupation p.2))
      (actual_covariant_frozen_scalar_gamma_commutator S x a b I Ω k p.1.2.1 p.1.2.2.1 p.1.2.2.2)
    simpa only [actualCovariantFrozenScalarPairState,Finsupp.smul_apply,smul_eq_mul] using H.symm

theorem actual_covariant_live_coefficient_gap_gamma (S : SpectralPort ι)
    (x a b I Ω E₀ : ℝ) (hI : 0<I) (hΩ : 0<Ω) (k : κ→ℝ) (ord : Site≃Fin (Fintype.card Site))
    (π : κ≃κ) (hπ : ∀ t,k (π t)= -k t) (p : ActualMountSidebandLabel κ ι) :
    actualCovariantLiveCoefficient S x a b I Ω E₀ k ord p =
      (-Complex.I*((actualCovariantGammaGap S x a b k p+actualMountVacuumSidebandEnergy Ω p:ℝ):ℂ))*
        actualCovariantGamma S x a b I Ω k ord p := by
  unfold actualCovariantLiveCoefficient actualCovariantGamma actualCovariantGammaGap actualMountVacuumSidebandEnergy
  rcases p with ⟨⟨q,t,i,j⟩,n⟩
  cases q
  · exact actual_covariant_live_scalar_gamma_commutator S x a b I Ω E₀ hI hΩ k t i j
      (actualMountBoundedOccupation n)
  · exact actual_covariant_live_dirac_gamma_commutator S x a b I Ω E₀ hI hΩ k ord π hπ t i j
      (actualMountBoundedOccupation n)

def covariantMeasuredAmplitudeQuotient {L : Type*} [Fintype L] (E : L→ℝ) (g : L→ℂ) (z : ℝ) : ℝ :=
  2*∑ l, ‖g l‖^2/(E l*(E l^2+z))

theorem covariant_amplitude_quotient_identity {L : Type*} [Fintype L] (E : L→ℝ) (γ : L→ℂ)
    (g : L→ℂ) (z : ℝ) (hE : ∀ l,0<E l) (hz : 0≤z)
    (h : ∀ l,g l=(-Complex.I*(E l:ℂ))*γ l) :
    covariantMeasuredAmplitudeQuotient E g z =
      DressedCovariance.quotient E (fun l => ‖γ l‖^2) z := by
  unfold covariantMeasuredAmplitudeQuotient DressedCovariance.quotient
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [h l,norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (hE l),mul_pow]
  field_simp [(hE l).ne',(add_pos_of_pos_of_nonneg (sq_pos_of_pos (hE l)) hz).ne'] <;> ring

theorem actual_covariant_graph_response_comparison (S : SpectralPort ι)
    (x a b I Ω E₀ : ℝ) (hI : 0<I) (hΩ : 0<Ω) (k : κ→ℝ) (ord : Site≃Fin (Fintype.card Site))
    (π : κ≃κ) (hπ : ∀ t,k (π t)= -k t) (z : ℝ) (hz : 0≤z) :
    let d := actualCovariantGammaGap S x a b k
    let e := actualMountVacuumSidebandEnergy (κ:=κ) (ι:=ι) Ω
    let w := actualCovariantGammaWeight S x a b I Ω k ord
    let Kfull := covariantMeasuredAmplitudeQuotient (fun p => d p+e p)
      (actualCovariantLiveCoefficient S x a b I Ω E₀ k ord) z
    let Kfrozen := covariantMeasuredAmplitudeQuotient d
      (actualCovariantFrozenCoefficient S x a b I Ω k ord) z
    Kfull = DressedCovariance.quotient (fun p => d p+e p) w z ∧
      Kfrozen = DressedCovariance.quotient d w z ∧
      Kfull-Kfrozen=2*∑ p, DressedCovariance.thresholdTerm d e w z p := by
  intro d e w Kfull Kfrozen
  have hd (p : ActualMountSidebandLabel κ ι) : 0<d p :=
    actual_covariant_pair_gap_positive S x a b (k p.1.2.1) p.1.2.2.1 p.1.2.2.2
  have he (p : ActualMountSidebandLabel κ ι) : 0≤e p :=
    mul_nonneg (Nat.cast_nonneg _) hΩ.le
  have hf : Kfull = DressedCovariance.quotient (fun p => d p+e p) w z :=
    covariant_amplitude_quotient_identity _ (actualCovariantGamma S x a b I Ω k ord) _ z
      (fun p => add_pos_of_pos_of_nonneg (hd p) (he p)) hz
      (actual_covariant_live_coefficient_gap_gamma S x a b I Ω E₀ hI hΩ k ord π hπ)
  have hq : Kfrozen = DressedCovariance.quotient d w z :=
    covariant_amplitude_quotient_identity _ (actualCovariantGamma S x a b I Ω k ord) _ z hd hz
      (actual_covariant_frozen_coefficient_gap_gamma S x a b I Ω k ord)
  exact ⟨hf,hq,by rw [hf,hq,DressedCovariance.original_covariant_discrepancy d e w z hd he hz]⟩

#print axioms actual_covariant_live_scalar_gamma_commutator
#print axioms actual_covariant_live_dirac_gamma_commutator
#print axioms actual_covariant_frozen_coefficient_gap_gamma
#print axioms actual_covariant_live_coefficient_gap_gamma
#print axioms actual_covariant_graph_response_comparison
end SAQG.Full.Dynamics
