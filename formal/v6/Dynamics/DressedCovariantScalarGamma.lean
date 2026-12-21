import Dynamics.DressedCovariantFockOperator
import Dynamics.DressedScalarMountGraph
import Dynamics.DressedCovariantDiracGamma
import Mathlib.Tactic.Module

/-! The simultaneous scalar coordinate/momentum rotation is generated
by i(π† A φ - φ† A π). Neutral normal ordering removes its actual
vacuum contraction pointwise in Y. The resulting graph is distinct
from the signed finite-mount scalar mass insertion. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum DressedMountFock
open scoped Matrix TensorProduct
set_option maxHeartbeats 1350000
variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => (ι×Copy)

def scalarCovariantMomentum [Fintype ν] [DecidableEq ν] (e r : ν→ℝ) (j : ν) :
    State (ν⊕ν) →ₗ[ℂ] State (ν⊕ν) :=
  (-(Complex.I*(e j:ℂ)*(r j:ℂ))) • (lowering (Sum.inl j)-raising (Sum.inr j))

def scalarCovariantMomentumAdjoint [Fintype ν] [DecidableEq ν] (e r : ν→ℝ) (i : ν) :
    State (ν⊕ν) →ₗ[ℂ] State (ν⊕ν) :=
  (Complex.I*(e i:ℂ)*(r i:ℂ)) • (raising (Sum.inl i)-lowering (Sum.inr i))

def scalarCovariantPairKet [DecidableEq ν] (i j : ν) : State (ν⊕ν) :=
  ket (oneQuantum (Sum.inl i)+oneQuantum (Sum.inr j))

private theorem scalar_covariant_raise_on_antiparticle [Fintype ν] [DecidableEq ν] (i j : ν) :
    raising (Sum.inl i) (ket (oneQuantum (Sum.inr j)))=scalarCovariantPairKet i j := by
  have hz : oneQuantum (Sum.inr j : ν⊕ν) (Sum.inl i)=0 := by simp [oneQuantum]
  rw [raising_ket,hz]
  simp [scalarCovariantPairKet,add_comm]

private theorem scalar_covariant_lower_on_antiparticle [Fintype ν] [DecidableEq ν] (i j : ν) :
    lowering (Sum.inr i : ν⊕ν) (ket (oneQuantum (Sum.inr j : ν⊕ν)))=
      (if i=j then vacuum else 0) := by
  rw [lowering_ket]
  by_cases h : i=j
  · subst j
    have hz : oneQuantum (Sum.inr i : ν⊕ν)-oneQuantum (Sum.inr i)=0 := by
      funext p
      exact Nat.sub_self _
    simp [oneQuantum,hz,vacuum]
  · have hz : oneQuantum (Sum.inr j : ν⊕ν) (Sum.inr i)=0 := by simp [oneQuantum,h]
    simp [hz,h]

theorem scalar_covariant_momentum_vacuum [Fintype ν] [DecidableEq ν] (e r : ν→ℝ) (j : ν) :
    scalarCovariantMomentum e r j vacuum =
      (Complex.I*(e j:ℂ)*(r j:ℂ)) • ket (oneQuantum (Sum.inr j)) := by
  simp [scalarCovariantMomentum,vacuum,raising_ket,lowering_ket]

theorem scalar_covariant_momentum_adjoint_field_vacuum [Fintype ν] [DecidableEq ν]
    (e r : ν→ℝ) (i j : ν) :
    scalarCovariantMomentumAdjoint e r i (scalarNumberField r j vacuum) =
      (Complex.I*((e i:ℂ)*(r i:ℂ)*(r j:ℂ))) •
        (scalarCovariantPairKet i j-(if i=j then vacuum else 0)) := by
  rw [scalar_number_field_vacuum,LinearMap.map_smul]
  simp only [scalarCovariantMomentumAdjoint,LinearMap.smul_apply,LinearMap.sub_apply,
    scalar_covariant_raise_on_antiparticle,scalar_covariant_lower_on_antiparticle,smul_smul]
  congr 1
  ring

theorem scalar_covariant_field_adjoint_momentum_vacuum [Fintype ν] [DecidableEq ν]
    (e r : ν→ℝ) (i j : ν) :
    scalarNumberFieldAdjoint r i (scalarCovariantMomentum e r j vacuum) =
      (Complex.I*((e j:ℂ)*(r i:ℂ)*(r j:ℂ))) •
        (scalarCovariantPairKet i j+(if i=j then vacuum else 0)) := by
  rw [scalar_covariant_momentum_vacuum,LinearMap.map_smul]
  simp only [scalarNumberFieldAdjoint,LinearMap.smul_apply,LinearMap.add_apply,
    scalar_covariant_raise_on_antiparticle,scalar_covariant_lower_on_antiparticle,smul_smul]
  congr 1
  ring

def scalarCovariantQuietContraction [DecidableEq ν] (e r : ν→ℝ) (i j : ν) : ℂ :=
  if i=j then (((e i:ℂ)+(e j:ℂ))*(r i:ℂ)*(r j:ℂ)) else 0

def scalarCovariantNeutralCharge [Fintype ν] [DecidableEq ν] (e r : ν→ℝ) (i j : ν) :
    State (ν⊕ν) →ₗ[ℂ] State (ν⊕ν) :=
  Complex.I • ((scalarCovariantMomentumAdjoint e r i).comp (scalarNumberField r j)-
    (scalarNumberFieldAdjoint r i).comp (scalarCovariantMomentum e r j))-
      scalarCovariantQuietContraction e r i j • LinearMap.id

theorem scalar_covariant_neutral_charge_vacuum [Fintype ν] [DecidableEq ν]
    (e r : ν→ℝ) (i j : ν) :
    scalarCovariantNeutralCharge e r i j vacuum =
      (((e j:ℂ)-(e i:ℂ))*(r i:ℂ)*(r j:ℂ)) • scalarCovariantPairKet i j := by
  unfold scalarCovariantNeutralCharge
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,LinearMap.comp_apply,
    scalar_covariant_momentum_adjoint_field_vacuum,scalar_covariant_field_adjoint_momentum_vacuum,
    smul_sub,smul_smul,← mul_assoc Complex.I Complex.I,Complex.I_mul_I,neg_one_mul]
  unfold scalarCovariantQuietContraction
  by_cases h : i=j
  · subst j
    simp only [ite_true]
    module
  · simp only [if_neg h,sub_zero,add_zero,smul_zero,zero_smul]
    module

theorem scalar_covariant_quiet_matrix_element_zero [Fintype ν] [DecidableEq ν]
    (e r : ν→ℝ) (i j : ν) :
    scalarCovariantNeutralCharge e r i j vacuum (0:Occupation (ν⊕ν))=0 := by
  have h : oneQuantum (Sum.inl i)+oneQuantum (Sum.inr j) ≠ (0:Occupation (ν⊕ν)) := by
    intro he
    have H := congrArg quanta he
    rw [doubleQuantum_quanta,vacuum_quanta] at H
    omega
  rw [scalar_covariant_neutral_charge_vacuum]
  simp [scalarCovariantPairKet,ket,Finsupp.single_apply,h,Ne.symm h]

def actualCovariantScalarNormalization (S : SpectralPort ι) (x a b : ℝ) (k : κ→ℝ)
    (p : κ×M) : ℝ :=
  (Real.sqrt (2*actualCovariantMatterEnergy S x a b (k p.1) p.2))⁻¹

theorem actual_covariant_scalar_normalization (S : SpectralPort ι) (x a b : ℝ)
    (k : κ→ℝ) (p : κ×M) :
    2*actualCovariantMatterEnergy S x a b (k p.1) p.2*
      (actualCovariantScalarNormalization S x a b k p)^2=1 := by
  let E := actualCovariantMatterEnergy S x a b (k p.1) p.2
  have hE : 0<E := actual_covariant_matter_energy_positive S x a b (k p.1) p.2
  change 2*E*((Real.sqrt (2*E))⁻¹)^2=1
  rw [inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity : 2*E ≠ 0)]

def actualCovariantMountedScalarGenerator (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ) :
    ScalarMountState κ ι →ₗ[ℂ] ScalarMountState κ ι :=
  let e := fun p : κ×M => actualCovariantMatterEnergy S x a b (k p.1) p.2
  let r := actualCovariantScalarNormalization S x a b k
  ∑ t : κ, ∑ i : M, ∑ j : M,
    TensorProduct.map (actualCovariantMountOperator S x a b (varianceScale I Ω) i j)
      (scalarCovariantNeutralCharge e r (t,i) (t,j))

def actualCovariantScalarPairState (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (t : κ) (i j : M) : State (OctetMountIndex ι) :=
  let e := fun p : κ×M => actualCovariantMatterEnergy S x a b (k p.1) p.2
  let r := actualCovariantScalarNormalization S x a b k
  (((e (t,j):ℂ)-(e (t,i):ℂ))*(r (t,i):ℂ)*(r (t,j):ℂ)) •
    actualCovariantMountOperator S x a b (varianceScale I Ω) i j vacuum

theorem actual_covariant_scalar_generator_on_true_product_vacuum
    (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ) :
    actualCovariantMountedScalarGenerator S x a b I Ω k (vacuum ⊗ₜ[ℂ] vacuum) =
      ∑ t : κ, ∑ i : M, ∑ j : M,
        actualCovariantScalarPairState S x a b I Ω k t i j ⊗ₜ[ℂ]
          scalarCovariantPairKet (t,i) (t,j) := by
  unfold actualCovariantMountedScalarGenerator actualCovariantScalarPairState
  simp only [LinearMap.sum_apply,TensorProduct.map_tmul,scalar_covariant_neutral_charge_vacuum,
    TensorProduct.tmul_smul,TensorProduct.smul_tmul']

theorem actual_covariant_scalar_pair_no_higher_mount_sideband
    (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ) (t : κ) (i j : M)
    (n : Occupation (OctetMountIndex ι)) (hn : 2<quanta n) :
    actualCovariantScalarPairState S x a b I Ω k t i j n=0 := by
  simp only [actualCovariantScalarPairState,Finsupp.smul_apply,
    actual_covariant_mount_operator_vacuum_no_higher S x a b (varianceScale I Ω) i j n hn,smul_zero]

theorem actual_covariant_frozen_scalar_gamma_commutator
    (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ) (t : κ) (i j : M) :
    let e := fun p : κ×M => actualCovariantMatterEnergy S x a b (k p.1) p.2
    let r := actualCovariantScalarNormalization S x a b k
    let μ := actualCovariantBodyMass S x a b
    (-Complex.I*((e (t,i):ℂ)+(e (t,j):ℂ))) •
      actualCovariantScalarPairState S x a b I Ω k t i j =
    (Complex.I*((μ i:ℂ)^2-(μ j:ℂ)^2)*(r (t,i):ℂ)*(r (t,j):ℂ)) •
      actualCovariantMountOperator S x a b (varianceScale I Ω) i j vacuum := by
  intro e r μ
  have hi : (e (t,i))^2=(k t)^2+(μ i)^2 :=
    mounted_dirac_energy_square (k t) (μ i)
  have hj : (e (t,j))^2=(k t)^2+(μ j)^2 :=
    mounted_dirac_energy_square (k t) (μ j)
  have hsq : (e (t,i))^2-(e (t,j))^2=(μ i)^2-(μ j)^2 := by linarith only [hi,hj]
  have hsqC : (e (t,i):ℂ)^2-(e (t,j):ℂ)^2=(μ i:ℂ)^2-(μ j:ℂ)^2 := by exact_mod_cast hsq
  unfold actualCovariantScalarPairState
  change (-Complex.I*((e (t,i):ℂ)+(e (t,j):ℂ))) •
    ((((e (t,j):ℂ)-(e (t,i):ℂ))*(r (t,i):ℂ)*(r (t,j):ℂ)) •
      actualCovariantMountOperator S x a b (varianceScale I Ω) i j vacuum)=_
  rw [smul_smul]
  congr 1
  rw [← hsqC]
  ring

#print axioms scalar_covariant_neutral_charge_vacuum
#print axioms scalar_covariant_quiet_matrix_element_zero
#print axioms actual_covariant_scalar_normalization
#print axioms actual_covariant_scalar_generator_on_true_product_vacuum
#print axioms actual_covariant_scalar_pair_no_higher_mount_sideband
#print axioms actual_covariant_frozen_scalar_gamma_commutator
end SAQG.Full.Dynamics
