import Dynamics.DressedCovariantDiracGamma

/-! The original positive-frame held Dirac mass variation agrees exactly
with the frozen gamma commutator. The signed contact is never used. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum DressedMountFock
open scoped Matrix TensorProduct
set_option maxHeartbeats 1100000
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => (ι×Copy)
local notation "K" => (κ×M)
local notation "Site" => (K⊕K)

theorem covariant_dirac_frozen_spin_commutator (k μ ν : ℝ) (hμ : μ≠0) (hν : ν≠0) :
    let u := mountedDiracPlus k μ
    let v := mountedDiracMinus k ν
    ((μ+ν:ℝ):ℂ)*mountedDiracSpinMatrixElement u v =
      (-Complex.I*((mountedDiracE k μ:ℂ)+(mountedDiracE k ν:ℂ)))*
        covariantDiracChiralMatrixElement u v := by
  intro u v
  let E := mountedDiracE k μ
  let F := mountedDiracE k ν
  have hu : mountedDiracBlock k μ *ᵥ u = E • u := (finite_axial_dirac_spinors k μ hμ).1
  have hv : mountedDiracBlock k ν *ᵥ v = (-F) • v := (finite_axial_dirac_spinors k ν hν).2.1
  have hu₀ : k*u 0+μ*u 1=E*u 0 := by
    simpa [mountedDiracBlock,Matrix.mulVec_apply,dotProduct,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul]
      using congrFun hu (0:Fin 2)
  have hu₁ : μ*u 0+(-k)*u 1=E*u 1 := by
    simpa [mountedDiracBlock,Matrix.mulVec_apply,dotProduct,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul]
      using congrFun hu (1:Fin 2)
  have hv₀ : k*v 0+ν*v 1=(-F)*v 0 := by
    simpa [mountedDiracBlock,Matrix.mulVec_apply,dotProduct,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul]
      using congrFun hv (0:Fin 2)
  have hv₁ : ν*v 0+(-k)*v 1=(-F)*v 1 := by
    simpa [mountedDiracBlock,Matrix.mulVec_apply,dotProduct,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul]
      using congrFun hv (1:Fin 2)
  have h : (μ+ν)*(u 1*v 0-u 0*v 1)=-(E+F)*(-(u 0)*v 0+u 1*v 1) := by
    linear_combination v 0*hu₀-v 1*hu₁-u 0*hv₀+u 1*hv₁
  have hC : ((μ:ℂ)+(ν:ℂ))*((u 1:ℂ)*(v 0:ℂ)-(u 0:ℂ)*(v 1:ℂ)) =
    -((E:ℂ)+(F:ℂ))*(-(u 0:ℂ)*(v 0:ℂ)+(u 1:ℂ)*(v 1:ℂ)) := by exact_mod_cast h
  rw [mounted_dirac_signed_spin_matrix_entry,covariant_dirac_chiral_matrix_entry]
  push_cast
  change ((μ:ℂ)+(ν:ℂ))*(Complex.I*((u 1:ℂ)*(v 0:ℂ)-(u 0:ℂ)*(v 1:ℂ))) =
    (-Complex.I*((E:ℂ)+(F:ℂ)))*(-(u 0:ℂ)*(v 0:ℂ)+(u 1:ℂ)*(v 1:ℂ))
  linear_combination Complex.I*hC

def actualCovariantFrozenDiracPairState (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : Site≃Fin (Fintype.card Site)) (t : κ) (p h : M) : State (OctetMountIndex ι) :=
  let u := actualCovariantDiracSpin S x a b (k t)
  (mountedDiracSpinMatrixElement (u (.inl p)) (u (.inr h))*
    actualDiracSeaPhase ord (t,p) (t,h)) •
    actualCovariantMountGramInFrame S x a b (varianceScale I Ω) p h vacuum

theorem actual_covariant_frozen_dirac_gamma_commutator (S : SpectralPort ι)
    (x a b I Ω : ℝ) (k : κ→ℝ) (ord : Site≃Fin (Fintype.card Site)) (t : κ) (p h : M) :
    let e := fun i => actualCovariantMatterEnergy S x a b (k t) i
    (-Complex.I*((e p:ℂ)+(e h:ℂ))) • actualCovariantDiracPairState S x a b I Ω k ord t p h =
      actualCovariantFrozenDiracPairState S x a b I Ω k ord t p h := by
  intro e
  let μ := actualCovariantBodyMass S x a b
  let A := actualCovariantMountOperator S x a b (varianceScale I Ω) p h
  let Q := actualCovariantMountGramInFrame S x a b (varianceScale I Ω) p h
  have hA : ((μ p+μ h:ℝ):ℂ) • A=Q :=
    actual_covariant_mount_operator_solves_diagonal_sylvester S x a b (varianceScale I Ω) p h
  have hVac := congrArg (fun T : State (OctetMountIndex ι)→ₗ[ℂ]State (OctetMountIndex ι) =>
    T vacuum) hA
  change ((μ p+μ h:ℝ):ℂ) • A vacuum=Q vacuum at hVac
  let u := actualCovariantDiracSpin S x a b (k t)
  have hSpin : ((μ p+μ h:ℝ):ℂ)*mountedDiracSpinMatrixElement (u (.inl p)) (u (.inr h)) =
      (-Complex.I*((e p:ℂ)+(e h:ℂ)))*covariantDiracChiralMatrixElement (u (.inl p)) (u (.inr h)) :=
    covariant_dirac_frozen_spin_commutator (k t) (μ p) (μ h)
      (actual_covariant_body_mass_positive S x a b p).ne'
      (actual_covariant_body_mass_positive S x a b h).ne'
  let phase := actualDiracSeaPhase ord (t,p) (t,h)
  change (-Complex.I*((e p:ℂ)+(e h:ℂ))) •
    ((covariantDiracChiralMatrixElement (u (.inl p)) (u (.inr h))*phase) • A vacuum) =
    (mountedDiracSpinMatrixElement (u (.inl p)) (u (.inr h))*phase) • Q vacuum
  rw [← hVac,smul_smul,smul_smul,← mul_assoc,← hSpin]
  congr 1
  ring

#print axioms covariant_dirac_frozen_spin_commutator
#print axioms actual_covariant_frozen_dirac_gamma_commutator
end SAQG.Full.Dynamics
