import Dynamics.DressedCovariantSharedGamma
import Dynamics.DressedCovariantGammaResponse

/-! The source uses a single copy of the moving mount. Its full shared
conjugation commutator on the true quiet state is exactly the sum of
the independently derived Dirac and scalar transition graphs with
their respective spectators in their actual vacuum. -/
noncomputable section
namespace SAQG.Full.Dynamics
open SAQG.Quantum DressedMountFock
open scoped TensorProduct
set_option maxHeartbeats 1500000

section General
variable {A D M : Type*} [AddCommGroup A] [AddCommGroup D] [AddCommGroup M]
  [Module ℂ A] [Module ℂ D] [Module ℂ M]

def covariantSharedDiracPack (m : M) : (A ⊗[ℂ] D) →ₗ[ℂ] (A ⊗[ℂ] (D ⊗[ℂ] M)) :=
  (TensorProduct.assoc ℂ A D M).toLinearMap.comp ((TensorProduct.mk ℂ (A ⊗[ℂ] D) M).flip m)

def covariantSharedScalarPack (d : D) : (A ⊗[ℂ] M) →ₗ[ℂ] (A ⊗[ℂ] (D ⊗[ℂ] M)) :=
  covariantSharedScalarUnpack.toLinearMap.comp ((TensorProduct.mk ℂ (A ⊗[ℂ] M) D).flip d)

theorem covariant_shared_dirac_pack_tmul (a : A) (d : D) (m : M) :
    covariantSharedDiracPack m (a ⊗ₜ[ℂ] d)=a ⊗ₜ[ℂ] (d ⊗ₜ[ℂ] m) :=
  by rfl

theorem covariant_shared_scalar_pack_tmul (a : A) (d : D) (m : M) :
    covariantSharedScalarPack d (a ⊗ₜ[ℂ] m)=a ⊗ₜ[ℂ] (d ⊗ₜ[ℂ] m) :=
  covariant_shared_scalar_unpack_tmul a d m

def covariantTwoFree (H₁ : Module.End ℂ A) (H₂ : Module.End ℂ D) :
    Module.End ℂ (A ⊗[ℂ] D) :=
  TensorProduct.map H₁ LinearMap.id+TensorProduct.map LinearMap.id H₂

def covariantSharedFree (HA : Module.End ℂ A) (HD : Module.End ℂ D)
    (HM : Module.End ℂ M) : Module.End ℂ (A ⊗[ℂ] (D ⊗[ℂ] M)) :=
  covariantTwoFree HA (covariantTwoFree HD HM)

theorem covariant_shared_free_on_dirac_pack
    (HA : Module.End ℂ A) (HD : Module.End ℂ D) (HM : Module.End ℂ M)
    (v : A ⊗[ℂ] D) (m : M) :
    covariantSharedFree HA HD HM (covariantSharedDiracPack m v) =
      covariantSharedDiracPack m (covariantTwoFree HA HD v)+covariantSharedDiracPack (HM m) v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a d =>
    simp only [covariantSharedFree,covariantTwoFree,LinearMap.add_apply,TensorProduct.map_tmul,
      LinearMap.id_apply,covariant_shared_dirac_pack_tmul,map_add,TensorProduct.tmul_add,add_assoc]
  | add v w hv hw =>
    simp only [map_add,hv,hw]
    abel

theorem covariant_shared_free_on_scalar_pack
    (HA : Module.End ℂ A) (HD : Module.End ℂ D) (HM : Module.End ℂ M)
    (v : A ⊗[ℂ] M) (d : D) :
    covariantSharedFree HA HD HM (covariantSharedScalarPack d v) =
      covariantSharedScalarPack d (covariantTwoFree HA HM v)+covariantSharedScalarPack (HD d) v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    simp only [covariantSharedFree,covariantTwoFree,LinearMap.add_apply,TensorProduct.map_tmul,
      LinearMap.id_apply,covariant_shared_scalar_pack_tmul,map_add,TensorProduct.tmul_add]
    abel
  | add v w hv hw =>
    simp only [map_add,hv,hw]
    abel

private theorem covariant_dirac_pack_natural (G : Module.End ℂ (A ⊗[ℂ] D)) (v : A ⊗[ℂ] D) (m : M) :
    covariantExtendSharedDirac G (covariantSharedDiracPack m v)=covariantSharedDiracPack m (G v) := by
  simp [covariantExtendSharedDirac,covariantSharedDiracPack]

private theorem covariant_scalar_pack_natural (G : Module.End ℂ (A ⊗[ℂ] M)) (v : A ⊗[ℂ] M) (d : D) :
    covariantExtendSharedScalar G (covariantSharedScalarPack d v)=covariantSharedScalarPack d (G v) := by
  simp [covariantExtendSharedScalar,covariantSharedScalarPack]

private theorem covariant_dirac_pack_zero (v : A ⊗[ℂ] D) :
    covariantSharedDiracPack (0:M) v=0 := by simp [covariantSharedDiracPack]

private theorem covariant_scalar_pack_zero (v : A ⊗[ℂ] M) :
    covariantSharedScalarPack (0:D) v=0 := by simp [covariantSharedScalarPack]

theorem covariant_shared_joint_live_is_sector_sum_on_quiet
    (HA : Module.End ℂ A) (HD : Module.End ℂ D) (HM : Module.End ℂ M)
    (GD : Module.End ℂ (A ⊗[ℂ] D)) (GM : Module.End ℂ (A ⊗[ℂ] M))
    (a : A) (d : D) (m : M) (hd : HD d=0) (hm : HM m=0) :
    covariantConjugationJet (covariantExtendSharedDirac GD+covariantExtendSharedScalar GM)
      (covariantSharedFree HA HD HM) (a ⊗ₜ[ℂ] (d ⊗ₜ[ℂ] m)) =
        covariantSharedDiracPack m (covariantConjugationJet GD (covariantTwoFree HA HD) (a ⊗ₜ[ℂ] d))+
        covariantSharedScalarPack d (covariantConjugationJet GM (covariantTwoFree HA HM) (a ⊗ₜ[ℂ] m)) := by
  let v := a ⊗ₜ[ℂ] (d ⊗ₜ[ℂ] m)
  let L := covariantSharedFree HA HD HM
  let Pd := covariantSharedDiracPack m (A:=A) (D:=D)
  let Ps := covariantSharedScalarPack d (A:=A) (M:=M)
  have Hd (w : A ⊗[ℂ] D) : L (Pd w)=Pd (covariantTwoFree HA HD w) := by
    simp only [L,Pd,covariant_shared_free_on_dirac_pack,hm,covariant_dirac_pack_zero,add_zero]
  have Hs (w : A ⊗[ℂ] M) : L (Ps w)=Ps (covariantTwoFree HA HM w) := by
    simp only [L,Ps,covariant_shared_free_on_scalar_pack,hd,covariant_scalar_pack_zero,add_zero]
  have hvd : v=Pd (a ⊗ₜ[ℂ] d) := (covariant_shared_dirac_pack_tmul a d m).symm
  have hvs : v=Ps (a ⊗ₜ[ℂ] m) := (covariant_shared_scalar_pack_tmul a d m).symm
  have gd (w : A ⊗[ℂ] D) : covariantExtendSharedDirac GD (Pd w)=Pd (GD w) :=
    covariant_dirac_pack_natural GD w m
  have gs (w : A ⊗[ℂ] M) : covariantExtendSharedScalar GM (Ps w)=Ps (GM w) :=
    covariant_scalar_pack_natural GM w d
  have hld : covariantExtendSharedDirac GD (L v)=Pd (GD (covariantTwoFree HA HD (a ⊗ₜ[ℂ] d))) := by
    rw [hvd,Hd,gd]
  have hls : covariantExtendSharedScalar GM (L v)=Ps (GM (covariantTwoFree HA HM (a ⊗ₜ[ℂ] m))) := by
    rw [hvs,Hs,gs]
  have hgd : covariantExtendSharedDirac GD v=Pd (GD (a ⊗ₜ[ℂ] d)) := by rw [hvd,gd]
  have hgs : covariantExtendSharedScalar GM v=Ps (GM (a ⊗ₜ[ℂ] m)) := by rw [hvs,gs]
  change covariantConjugationJet _ L v = (Pd _) + (Ps _)
  simp only [covariantConjugationJet,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,
    LinearMap.add_apply,hld,hls,hgd,hgs,map_add,Hd,Hs,map_smul,map_sub,smul_sub,smul_add]
  abel
end General

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "K" => (κ×(ι×Copy))
local notation "Site" => (K⊕K)

def actualCovariantSharedLiveJet (S : SpectralPort ι) (x a b I Ω E₀ : ℝ) (k : κ→ℝ)
    (ord : Site≃Fin (Fintype.card Site)) : Module.End ℂ (ActualCovariantSharedMountState κ ι) :=
  covariantConjugationJet (actualCovariantSharedGenerator S x a b I Ω k ord)
    (covariantSharedFree (actualQuadraticMount I Ω E₀)
      (covariantNumberDiagonal (actualCovariantDiracNumberEnergy S x a b k))
      (covariantNumberDiagonal (actualCovariantScalarNumberEnergy S x a b k)))

theorem actual_covariant_shared_live_jet_is_actual_sector_sum
    (S : SpectralPort ι) (x a b I Ω E₀ : ℝ) (k : κ→ℝ) (ord : Site≃Fin (Fintype.card Site)) :
    actualCovariantSharedLiveJet S x a b I Ω E₀ k ord actualCovariantSharedQuiet =
      covariantSharedDiracPack (vacuum : ScalarMatterState κ ι)
        (actualCovariantDiracLiveJet S x a b I Ω E₀ k ord
          (vacuum ⊗ₜ[ℂ] DressedFiniteSea.ket (DressedFiniteSea.quiet K)))+
      covariantSharedScalarPack (DressedFiniteSea.ket (DressedFiniteSea.quiet K))
        (actualCovariantScalarLiveJet S x a b I Ω E₀ k (vacuum ⊗ₜ[ℂ] vacuum)) := by
  have hd : covariantNumberDiagonal (actualCovariantDiracNumberEnergy S x a b k)
      (DressedFiniteSea.ket (DressedFiniteSea.quiet K))=0 := by
    rw [DressedFiniteSea.ket,covariant_number_diagonal_single,actual_covariant_dirac_quiet_energy,
      Complex.ofReal_zero,zero_smul]
  have hm : covariantNumberDiagonal (actualCovariantScalarNumberEnergy S x a b k)
      (vacuum : ScalarMatterState κ ι)=0 := by
    rw [show (vacuum : ScalarMatterState κ ι)=Finsupp.single 0 1 from rfl,
      covariant_number_diagonal_single,actual_covariant_scalar_quiet_energy,Complex.ofReal_zero,zero_smul]
  exact covariant_shared_joint_live_is_sector_sum_on_quiet _ _ _ _ _ _ _ _ hd hm

#print axioms covariant_shared_joint_live_is_sector_sum_on_quiet
#print axioms actual_covariant_shared_live_jet_is_actual_sector_sum
end SAQG.Full.Dynamics
