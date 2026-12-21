import Dynamics.DressedCovariantGammaCoefficients

/-! Both species act on one mounting tensor factor. The joint graph
is the actual sum on A ⊗ (Dirac ⊗ Scalar), not a mixture of two
independently sampled mounting states. -/
noncomputable section
namespace SAQG.Full.Dynamics
open SAQG.Quantum DressedMountFock
open scoped TensorProduct
set_option maxHeartbeats 1200000

section Generic
variable {A D M : Type*} [AddCommMonoid A] [AddCommMonoid D] [AddCommMonoid M]
  [Module ℂ A] [Module ℂ D] [Module ℂ M]

def covariantSharedScalarUnpack : ((A ⊗[ℂ] M) ⊗[ℂ] D) ≃ₗ[ℂ] (A ⊗[ℂ] (D ⊗[ℂ] M)) :=
  (TensorProduct.assoc ℂ A M D).trans
    (TensorProduct.congr (LinearEquiv.refl ℂ A) (TensorProduct.comm ℂ M D))

theorem covariant_shared_scalar_unpack_tmul (a : A) (d : D) (m : M) :
    covariantSharedScalarUnpack ((a ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] d) = a ⊗ₜ[ℂ] (d ⊗ₜ[ℂ] m) := by
  simp [covariantSharedScalarUnpack]

def covariantExtendSharedDirac (G : Module.End ℂ (A ⊗[ℂ] D)) :
    Module.End ℂ (A ⊗[ℂ] (D ⊗[ℂ] M)) :=
  let E := TensorProduct.assoc ℂ A D M
  E.toLinearMap.comp ((TensorProduct.map G LinearMap.id).comp E.symm.toLinearMap)

def covariantExtendSharedScalar (G : Module.End ℂ (A ⊗[ℂ] M)) :
    Module.End ℂ (A ⊗[ℂ] (D ⊗[ℂ] M)) :=
  let E := covariantSharedScalarUnpack (A:=A) (D:=D) (M:=M)
  E.toLinearMap.comp ((TensorProduct.map G LinearMap.id).comp E.symm.toLinearMap)

theorem covariant_extend_shared_dirac_tmul
    (G : Module.End ℂ (A ⊗[ℂ] D)) (a : A) (d : D) (m : M) :
    covariantExtendSharedDirac G (a ⊗ₜ[ℂ] (d ⊗ₜ[ℂ] m)) =
      TensorProduct.assoc ℂ A D M (G (a ⊗ₜ[ℂ] d) ⊗ₜ[ℂ] m) := by
  simp [covariantExtendSharedDirac]

theorem covariant_extend_shared_scalar_tmul
    (G : Module.End ℂ (A ⊗[ℂ] M)) (a : A) (d : D) (m : M) :
    covariantExtendSharedScalar G (a ⊗ₜ[ℂ] (d ⊗ₜ[ℂ] m)) =
      covariantSharedScalarUnpack (G (a ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] d) := by
  simp only [covariantExtendSharedScalar,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
  rw [← covariant_shared_scalar_unpack_tmul a d m,LinearEquiv.symm_apply_apply,
    TensorProduct.map_tmul,LinearMap.id_apply]
end Generic

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => (ι×Copy)
local notation "K" => (κ×M)
local notation "Site" => (K⊕K)
local notation "Mount" => State (OctetMountIndex ι)

abbrev ActualCovariantDiracState (κ ι : Type*) :=
  DressedFiniteSea.State ((κ×(ι×Copy))⊕(κ×(ι×Copy)))

abbrev ActualCovariantSharedMountState (κ ι : Type*) :=
  State (OctetMountIndex ι) ⊗[ℂ] (ActualCovariantDiracState κ ι ⊗[ℂ] ScalarMatterState κ ι)

def actualCovariantSharedQuiet :
    ActualCovariantSharedMountState κ ι :=
  vacuum ⊗ₜ[ℂ] (DressedFiniteSea.ket (DressedFiniteSea.quiet K) ⊗ₜ[ℂ] vacuum)

def actualCovariantSharedGenerator (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : Site≃Fin (Fintype.card Site)) :
    Module.End ℂ (ActualCovariantSharedMountState κ ι) :=
  covariantExtendSharedDirac (actualCovariantMountedDiracGenerator S x a b I Ω k ord)+
    covariantExtendSharedScalar (actualCovariantMountedScalarGenerator S x a b I Ω k)

theorem actual_covariant_shared_generator_on_true_product_vacuum (S : SpectralPort ι)
    (x a b I Ω : ℝ) (k : κ→ℝ) (ord : Site≃Fin (Fintype.card Site)) (p : κ≃κ)
    (hp : ∀ t,k (p t)= -k t) :
    actualCovariantSharedGenerator S x a b I Ω k ord actualCovariantSharedQuiet =
      (∑ t : κ, ∑ i : M, ∑ j : M,
        actualCovariantDiracPairState S x a b I Ω k ord t i j ⊗ₜ[ℂ]
          (DressedFiniteSea.ket (DressedFiniteSea.particleHole K (t,i) (t,j)) ⊗ₜ[ℂ] vacuum))+
      (∑ t : κ, ∑ i : M, ∑ j : M,
        actualCovariantScalarPairState S x a b I Ω k t i j ⊗ₜ[ℂ]
          (DressedFiniteSea.ket (DressedFiniteSea.quiet K) ⊗ₜ[ℂ]
            scalarCovariantPairKet (t,i) (t,j))) := by
  unfold actualCovariantSharedGenerator actualCovariantSharedQuiet
  rw [LinearMap.add_apply,covariant_extend_shared_dirac_tmul,covariant_extend_shared_scalar_tmul,
    actual_covariant_dirac_generator_on_true_product_vacuum S x a b I Ω k ord p hp,
    actual_covariant_scalar_generator_on_true_product_vacuum]
  simp only [TensorProduct.sum_tmul,map_sum,TensorProduct.assoc_tmul,
    covariant_shared_scalar_unpack_tmul]

#print axioms covariant_extend_shared_dirac_tmul
#print axioms covariant_extend_shared_scalar_tmul
#print axioms actual_covariant_shared_generator_on_true_product_vacuum
end SAQG.Full.Dynamics
