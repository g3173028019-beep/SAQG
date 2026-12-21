import Dynamics.DressedCovariantFockOperator
import Dynamics.DressedDiracMountGraph

/-! The finite positive-frame Dirac covariant charge actually creates
particle-hole states. Its diagonal sea term is canceled by a paired axial
regulator, not set to zero separately at each momentum. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum DressedMountFock
open scoped Matrix TensorProduct
set_option maxHeartbeats 1350000
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => (ι×Copy)
local notation "K" => (κ×M)
local notation "Site" => (K⊕K)
local notation "Mode" => (M⊕M)

def covariantPhysicalDiracSpinCharge : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-1,0;0,1]

def covariantDiracChiralMatrixElement (u v : Fin 2→ℝ) : ℂ :=
  (fun a => (u a:ℂ)) ⬝ᵥ (covariantPhysicalDiracSpinCharge *ᵥ (fun a => (v a:ℂ)))

theorem covariant_dirac_chiral_matrix_entry (u v : Fin 2→ℝ) :
    covariantDiracChiralMatrixElement u v= -(u 0:ℂ)*(v 0:ℂ)+(u 1:ℂ)*(v 1:ℂ) := by
  simp [covariantDiracChiralMatrixElement,covariantPhysicalDiracSpinCharge,dotProduct,
    Matrix.mulVec_apply,Fin.sum_univ_two]
  <;> ring

theorem covariant_dirac_negative_spin_charge (k μ : ℝ) (hμ : μ≠0) :
    covariantDiracChiralMatrixElement (mountedDiracMinus k μ) (mountedDiracMinus k μ) =
      ((k/mountedDiracE k μ:ℝ):ℂ) := by
  let E := mountedDiracE k μ
  let N := mountedDiracNorm k μ
  let v := mountedDiracMinus k μ
  have hE : E^2=k^2+μ^2 := mounted_dirac_energy_square k μ
  have hEp : 0<E := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg k)
    (sq_pos_of_ne_zero hμ))
  have hN : 0<N := mounted_dirac_norm_positive k μ hμ
  have hN2 : N^2=(E+k)^2+μ^2 := Real.sq_sqrt (by positivity)
  have hv₀ : v 0=N⁻¹*(-μ) := by simp [v,N,mountedDiracMinus,mountedDiracMinusRaw]
  have hv₁ : v 1=N⁻¹*(E+k) := by simp [v,N,E,mountedDiracMinus,mountedDiracMinusRaw]
  have hν : -(v 0)^2+(v 1)^2 = k/E := by
    rw [hv₀,hv₁]
    calc
      _ = ((E+k)^2-μ^2)/N^2 := by ring
      _ = (2*k*(E+k))/N^2 := by
        rw [show (E+k)^2-μ^2=2*k*(E+k) by nlinarith only [hE]]
      _ = k/E := by
        apply (div_eq_div_iff (pow_ne_zero 2 hN.ne') hEp.ne').2
        rw [hN2,show (E+k)^2+μ^2=2*E*(E+k) by nlinarith only [hE]]
        ring
  change covariantDiracChiralMatrixElement v v = ((k/E:ℝ):ℂ)
  rw [covariant_dirac_chiral_matrix_entry]
  have h : -(v 0)*(v 0)+(v 1)*(v 1)=k/E := by
    simpa only [pow_two,neg_mul] using hν
  exact_mod_cast h

theorem covariant_dirac_negative_spin_parity (k μ : ℝ) (hμ : μ≠0) :
    covariantDiracChiralMatrixElement (mountedDiracMinus (-k) μ) (mountedDiracMinus (-k) μ) =
      -covariantDiracChiralMatrixElement (mountedDiracMinus k μ) (mountedDiracMinus k μ) := by
  rw [covariant_dirac_negative_spin_charge _ _ hμ,covariant_dirac_negative_spin_charge _ _ hμ,
    show mountedDiracE (-k) μ=mountedDiracE k μ by simp [mountedDiracE],
    neg_div,Complex.ofReal_neg]

def actualCovariantMatterEnergy (S : SpectralPort ι) (x a b k : ℝ) (i : M) : ℝ :=
  mountedDiracE k (actualCovariantBodyMass S x a b i)

theorem actual_covariant_matter_energy_positive (S : SpectralPort ι) (x a b k : ℝ) (i : M) :
    0 < actualCovariantMatterEnergy S x a b k i :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg k)
    (sq_pos_of_pos (actual_covariant_body_mass_positive S x a b i)))

def actualCovariantDiracSpin (S : SpectralPort ι) (x a b k : ℝ) : Mode→Fin 2→ℝ :=
  Sum.elim (fun i => mountedDiracPlus k (actualCovariantBodyMass S x a b i))
    (fun i => mountedDiracMinus k (actualCovariantBodyMass S x a b i))

def actualCovariantDiracTerm (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : Site ≃ Fin (Fintype.card Site)) (t : κ) (p q : Mode) :
    DiracMountState κ ι →ₗ[ℂ] DiracMountState κ ι :=
  let u := actualCovariantDiracSpin S x a b (k t)
  let i := Sum.elim id id p
  let j := Sum.elim id id q
  covariantDiracChiralMatrixElement (u p) (u q) •
    TensorProduct.map (actualCovariantMountOperator S x a b (varianceScale I Ω) i j)
      ((DressedFiniteSea.creation ord (embedAxialSite t p)).comp
        (DressedFiniteSea.annihilation ord (embedAxialSite t q)))

def actualCovariantMountedDiracGenerator (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : Site ≃ Fin (Fintype.card Site)) :
    DiracMountState κ ι →ₗ[ℂ] DiracMountState κ ι :=
  ∑ t : κ, ∑ p : Mode, ∑ q : Mode, actualCovariantDiracTerm S x a b I Ω k ord t p q

def actualCovariantDiracPairState (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : Site ≃ Fin (Fintype.card Site)) (t : κ) (p h : M) :
    State (OctetMountIndex ι) :=
  let u := actualCovariantDiracSpin S x a b (k t)
  (covariantDiracChiralMatrixElement (u (.inl p)) (u (.inr h))*
      actualDiracSeaPhase ord (t,p) (t,h)) •
    actualCovariantMountOperator S x a b (varianceScale I Ω) p h vacuum

def actualCovariantDiracVacuumDiagonal (S : SpectralPort ι) (x a b k : ℝ) (i : M) : ℂ :=
  let u := actualCovariantDiracSpin S x a b k (.inr i)
  covariantDiracChiralMatrixElement u u

theorem actual_covariant_dirac_held_quiet_charge_zero (S : SpectralPort ι) (x a b : ℝ)
    (k : κ→ℝ) (p : κ≃κ) (hp : ∀ t,k (p t)= -k t) (i : M) :
    (∑ t, actualCovariantDiracVacuumDiagonal S x a b (k t) i)=0 := by
  let f := fun t : κ => actualCovariantDiracVacuumDiagonal S x a b (k t) i
  have hh (t : κ) : f (p t)= -f t := by
    unfold f
    rw [hp]
    change covariantDiracChiralMatrixElement
      (mountedDiracMinus (-k t) (actualCovariantBodyMass S x a b i))
      (mountedDiracMinus (-k t) (actualCovariantBodyMass S x a b i)) = _
    exact covariant_dirac_negative_spin_parity (k t) _ (actual_covariant_body_mass_positive S x a b i).ne'
  have he : (∑ t,f t) = -(∑ t,f t) := by
    calc
      _ = ∑ t,f (p t) := (p.sum_comp f).symm
      _ = _ := by simp only [hh,Finset.sum_neg_distrib]
  change (∑ t,f t)=0
  have H : (2:ℂ)*(∑ t,f t)=0 := by linear_combination he
  exact (mul_eq_zero.mp H).resolve_left (by norm_num)

private theorem covariant_dirac_positive_annihilation_zero
    (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : Site≃Fin (Fintype.card Site)) (t : κ) (p : Mode) (q : M) :
    actualCovariantDiracTerm S x a b I Ω k ord t p (.inl q)
      (vacuum ⊗ₜ[ℂ] DressedFiniteSea.ket (DressedFiniteSea.quiet K))=0 := by
  simp [actualCovariantDiracTerm,embedAxialSite,DressedFiniteSea.empty_sea_annihilation]

private theorem covariant_dirac_offdiagonal_occupied_zero
    (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : Site≃Fin (Fintype.card Site)) (t : κ) (p q : M) (h : p≠q) :
    actualCovariantDiracTerm S x a b I Ω k ord t (.inr p) (.inr q)
      (vacuum ⊗ₜ[ℂ] DressedFiniteSea.ket (DressedFiniteSea.quiet K))=0 := by
  have hNe : (t,p)≠(t,q) := fun e => h (congrArg Prod.snd e)
  simp [actualCovariantDiracTerm,embedAxialSite,
    DressedFiniteSea.occupied_target_blocks_off_diagonal_sea_pair ord _ _ hNe]

private theorem covariant_dirac_occupied_diagonal
    (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : Site≃Fin (Fintype.card Site)) (t : κ) (i : M) :
    actualCovariantDiracTerm S x a b I Ω k ord t (.inr i) (.inr i)
      (vacuum ⊗ₜ[ℂ] DressedFiniteSea.ket (DressedFiniteSea.quiet K)) =
    actualCovariantDiracVacuumDiagonal S x a b (k t) i •
      (actualCovariantMountOperator S x a b (varianceScale I Ω) i i vacuum ⊗ₜ[ℂ]
        DressedFiniteSea.ket (DressedFiniteSea.quiet K)) := by
  simp only [actualCovariantDiracTerm,LinearMap.smul_apply,TensorProduct.map_tmul,
    LinearMap.comp_apply,embedAxialSite,Sum.map_inr,Sum.elim_inr,id_eq,
    DressedFiniteSea.occupied_sea_diagonal_preserves_vacuum,actualCovariantDiracVacuumDiagonal]

private theorem covariant_dirac_true_particle_hole
    (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : Site≃Fin (Fintype.card Site)) (t : κ) (p h : M) :
    actualCovariantDiracTerm S x a b I Ω k ord t (.inl p) (.inr h)
      (vacuum ⊗ₜ[ℂ] DressedFiniteSea.ket (DressedFiniteSea.quiet K)) =
      actualCovariantDiracPairState S x a b I Ω k ord t p h ⊗ₜ[ℂ]
        DressedFiniteSea.ket (DressedFiniteSea.particleHole K (t,p) (t,h)) := by
  unfold actualCovariantDiracTerm actualCovariantDiracPairState actualDiracSeaPhase
  simp only [LinearMap.smul_apply,TensorProduct.map_tmul,LinearMap.comp_apply,embedAxialSite,
    Sum.map_inl,Sum.map_inr,Sum.elim_inl,Sum.elim_inr,id_eq,DressedFiniteSea.exact_sea_particle_hole,
    TensorProduct.tmul_smul,TensorProduct.smul_tmul',smul_smul]

theorem actual_covariant_dirac_generator_on_true_product_vacuum
    (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : Site ≃ Fin (Fintype.card Site)) (p : κ≃κ) (hp : ∀ t,k (p t)= -k t) :
    actualCovariantMountedDiracGenerator S x a b I Ω k ord
      (vacuum ⊗ₜ[ℂ] DressedFiniteSea.ket (DressedFiniteSea.quiet K)) =
      ∑ t : κ, ∑ i : M, ∑ h : M,
        actualCovariantDiracPairState S x a b I Ω k ord t i h ⊗ₜ[ℂ]
          DressedFiniteSea.ket (DressedFiniteSea.particleHole K (t,i) (t,h)) := by
  let F := fun (t : κ) (i j : Mode) => actualCovariantDiracTerm S x a b I Ω k ord t i j
    (vacuum ⊗ₜ[ℂ] DressedFiniteSea.ket (DressedFiniteSea.quiet K))
  let X := fun (t : κ) (i h : M) =>
    actualCovariantDiracPairState S x a b I Ω k ord t i h ⊗ₜ[ℂ]
      DressedFiniteSea.ket (DressedFiniteSea.particleHole K (t,i) (t,h))
  let W := fun i : M => actualCovariantMountOperator S x a b (varianceScale I Ω) i i vacuum ⊗ₜ[ℂ]
    DressedFiniteSea.ket (DressedFiniteSea.quiet K)
  let g := fun (t : κ) (i : M) => actualCovariantDiracVacuumDiagonal S x a b (k t) i
  have ht (t : κ) : (∑ i, ∑ j,F t i j) = (∑ i,∑ h,X t i h) + ∑ i,g t i • W i := by
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_sum_type]
      have h0 : (∑ j : M, F t (.inl i) (.inl j))=0 :=
        Finset.sum_eq_zero (fun j _ => covariant_dirac_positive_annihilation_zero S x a b I Ω k ord t (.inl i) j)
      rw [h0,zero_add]
      exact Finset.sum_congr rfl (fun h _ => covariant_dirac_true_particle_hole S x a b I Ω k ord t i h)
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_sum_type]
      have h0 : (∑ j : M, F t (.inr i) (.inl j))=0 :=
        Finset.sum_eq_zero (fun j _ => covariant_dirac_positive_annihilation_zero S x a b I Ω k ord t (.inr i) j)
      rw [h0,zero_add,Finset.sum_eq_single i]
      · exact covariant_dirac_occupied_diagonal S x a b I Ω k ord t i
      · exact fun j _ h => covariant_dirac_offdiagonal_occupied_zero S x a b I Ω k ord t i j h.symm
      · simp
  have hz : (∑ t : κ, ∑ i : M,g t i • W i)=0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_smul]
    change (∑ t, actualCovariantDiracVacuumDiagonal S x a b (k t) i) • W i = 0
    rw [actual_covariant_dirac_held_quiet_charge_zero S x a b k p hp i,zero_smul]
  unfold actualCovariantMountedDiracGenerator
  simp only [LinearMap.sum_apply]
  change (∑ t : κ, ∑ i, ∑ j, F t i j)=∑ t : κ, ∑ i, ∑ h,X t i h
  simp_rw [ht]
  rw [Finset.sum_add_distrib,hz,add_zero]

theorem actual_covariant_dirac_pair_no_higher_mount_sideband
    (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : Site ≃ Fin (Fintype.card Site)) (t : κ) (i j : M)
    (n : Occupation (OctetMountIndex ι)) (hn : 2<quanta n) :
    actualCovariantDiracPairState S x a b I Ω k ord t i j n=0 := by
  simp only [actualCovariantDiracPairState,Finsupp.smul_apply,
    actual_covariant_mount_operator_vacuum_no_higher S x a b (varianceScale I Ω) i j n hn,smul_zero]

#print axioms covariant_dirac_negative_spin_charge
#print axioms actual_covariant_dirac_held_quiet_charge_zero
#print axioms actual_covariant_dirac_generator_on_true_product_vacuum
#print axioms actual_covariant_dirac_pair_no_higher_mount_sideband
end SAQG.Full.Dynamics
