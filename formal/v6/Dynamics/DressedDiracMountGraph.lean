import Dynamics.DressedScalarMountGraph
import Dynamics.DressedDiracSpinGraph
import Dynamics.DressedFiniteSea

/-! The literal finite-axial Dirac particle-hole amplitudes from the
source's signed Y Γ₀ Yᵗ mass term. The input is the actual loaded
body, not an independently parametrized list of measured g's. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix TensorProduct
set_option maxHeartbeats 1300000
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => (ι×Copy)
local notation "K" => (κ×M)
local notation "Site" => (K⊕K)
local notation "Mode" => (M⊕M)

def embedAxialSite (t : κ) : Mode→Site :=
  Sum.map (fun i => (t,i)) (fun i => (t,i))

def mountedResolvedDiracSpin (S : SpectralPort ι) (x a b k : ℝ) :
    Mode→Fin 2→ℝ :=
  Sum.elim (fun i => mountedDiracPlus k (actualMountBodyEigenvalue S x a b i))
    (fun i => mountedDiracMinus k (actualMountBodyEigenvalue S x a b i))

abbrev DiracMountState (κ ι : Type*) :=
  DressedMountFock.State (OctetMountIndex ι) ⊗[ℂ] DressedFiniteSea.State ((κ×(ι×Copy))⊕(κ×(ι×Copy)))

def actualDiracGraphTerm (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : Site ≃ Fin (Fintype.card Site)) (t : κ) (p q : Mode) :
    DiracMountState κ ι →ₗ[ℂ] DiracMountState κ ι :=
  let u := mountedResolvedDiracSpin S x a b (k t)
  let i := Sum.elim id id p
  let j := Sum.elim id id q
  mountedDiracSpinMatrixElement (u p) (u q) •
    TensorProduct.map (actualMountContactInSignedFrame S x a b (DressedMountFock.varianceScale I Ω) i j)
      ((DressedFiniteSea.creation ord (embedAxialSite t p)).comp
        (DressedFiniteSea.annihilation ord (embedAxialSite t q)))

def actualMountedDiracInsertion (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : Site ≃ Fin (Fintype.card Site)) :
    DiracMountState κ ι →ₗ[ℂ] DiracMountState κ ι :=
  ∑ t : κ, ∑ p : Mode, ∑ q : Mode, actualDiracGraphTerm S x a b I Ω k ord t p q

def actualDiracSeaPhase (ord : Site ≃ Fin (Fintype.card Site)) (p h : K) : ℂ :=
  DressedFiniteSea.fermiSign ord (Sum.inr h) (DressedFiniteSea.quiet K)*
    DressedFiniteSea.fermiSign ord (Sum.inl p)
      (Function.update (DressedFiniteSea.quiet K) (Sum.inr h) false)

def actualDiracPairSidebandState (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : Site ≃ Fin (Fintype.card Site)) (t : κ) (p h : M) :
    DressedMountFock.State (OctetMountIndex ι) :=
  let u := mountedResolvedDiracSpin S x a b (k t)
  (mountedDiracSpinMatrixElement (u (.inl p)) (u (.inr h))*
      actualDiracSeaPhase ord (t,p) (t,h)) •
    actualMountContactInSignedFrame S x a b (DressedMountFock.varianceScale I Ω) p h
      DressedMountFock.vacuum

private theorem dirac_graph_positive_annihilation_zero (S : SpectralPort ι) (x a b I Ω : ℝ)
    (k : κ→ℝ) (ord : Site≃Fin (Fintype.card Site)) (t : κ) (p : Mode) (q : M) :
    actualDiracGraphTerm S x a b I Ω k ord t p (.inl q)
      (DressedMountFock.vacuum ⊗ₜ[ℂ] DressedFiniteSea.ket (DressedFiniteSea.quiet K))=0 := by
  simp [actualDiracGraphTerm,embedAxialSite,DressedFiniteSea.empty_sea_annihilation]

private theorem dirac_graph_occupied_to_occupied_zero (S : SpectralPort ι) (x a b I Ω : ℝ)
    (k : κ→ℝ) (ord : Site≃Fin (Fintype.card Site)) (t : κ) (p q : M) :
    actualDiracGraphTerm S x a b I Ω k ord t (.inr p) (.inr q)
      (DressedMountFock.vacuum ⊗ₜ[ℂ] DressedFiniteSea.ket (DressedFiniteSea.quiet K))=0 := by
  by_cases h : p=q
  · subst q
    simp [actualDiracGraphTerm,mounted_dirac_no_diagonal_ground_force]
  · have hNe : (t,p)≠(t,q) := fun h' => h (congrArg Prod.snd h')
    simp [actualDiracGraphTerm,embedAxialSite,
      DressedFiniteSea.occupied_target_blocks_off_diagonal_sea_pair ord _ _ hNe]

private theorem dirac_graph_true_particle_hole (S : SpectralPort ι) (x a b I Ω : ℝ)
    (k : κ→ℝ) (ord : Site≃Fin (Fintype.card Site)) (t : κ) (p h : M) :
    actualDiracGraphTerm S x a b I Ω k ord t (.inl p) (.inr h)
      (DressedMountFock.vacuum ⊗ₜ[ℂ] DressedFiniteSea.ket (DressedFiniteSea.quiet K))=
      actualDiracPairSidebandState S x a b I Ω k ord t p h ⊗ₜ[ℂ]
        DressedFiniteSea.ket (DressedFiniteSea.particleHole K (t,p) (t,h)) := by
  unfold actualDiracGraphTerm actualDiracPairSidebandState actualDiracSeaPhase
  simp only [LinearMap.smul_apply,TensorProduct.map_tmul,LinearMap.comp_apply,embedAxialSite,
    Sum.map_inl,Sum.map_inr,Sum.elim_inl,Sum.elim_inr,id_eq,DressedFiniteSea.exact_sea_particle_hole,
    TensorProduct.tmul_smul,TensorProduct.smul_tmul',smul_smul]

theorem actual_dirac_mount_insertion_on_true_product_vacuum
    (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : Site ≃ Fin (Fintype.card Site)) :
    actualMountedDiracInsertion S x a b I Ω k ord
      (DressedMountFock.vacuum ⊗ₜ[ℂ] DressedFiniteSea.ket (DressedFiniteSea.quiet K))=
      ∑ t : κ, ∑ p : M, ∑ h : M,
        actualDiracPairSidebandState S x a b I Ω k ord t p h ⊗ₜ[ℂ]
          DressedFiniteSea.ket (DressedFiniteSea.particleHole K (t,p) (t,h)) := by
  unfold actualMountedDiracInsertion
  simp only [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  let F := fun (p q : Mode) => actualDiracGraphTerm S x a b I Ω k ord t p q
    (DressedMountFock.vacuum ⊗ₜ[ℂ] DressedFiniteSea.ket (DressedFiniteSea.quiet K))
  change (∑ p, ∑ q, F p q)=_
  rw [Fintype.sum_sum_type]
  have hRight : (∑ p : M, ∑ q : Mode, F (.inr p) q)=0 := by
    apply Finset.sum_eq_zero
    intro p _
    rw [Fintype.sum_sum_type]
    have hPos : (∑ q : M, F (.inr p) (.inl q))=0 :=
      Finset.sum_eq_zero (fun q _ => dirac_graph_positive_annihilation_zero S x a b I Ω k ord t (.inr p) q)
    have hNeg : (∑ q : M, F (.inr p) (.inr q))=0 :=
      Finset.sum_eq_zero (fun q _ => dirac_graph_occupied_to_occupied_zero S x a b I Ω k ord t p q)
    rw [hPos,hNeg,zero_add]
  rw [hRight,add_zero]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.sum_sum_type]
  have hPos : (∑ q : M, F (.inl p) (.inl q))=0 :=
    Finset.sum_eq_zero (fun q _ => dirac_graph_positive_annihilation_zero S x a b I Ω k ord t (.inl p) q)
  rw [hPos,zero_add]
  exact Finset.sum_congr rfl (fun h _ => dirac_graph_true_particle_hole S x a b I Ω k ord t p h)

def finiteDiracSeaExcitationEnergy (S : SpectralPort ι) (x a b : ℝ) (k : κ→ℝ)
    (n : DressedFiniteSea.Occup Site) : ℝ :=
  ∑ p : K, ((if n (.inl p)=true then actualMountMatterEnergy S x a b (k p.1) p.2 else 0)+
    (if n (.inr p)=false then actualMountMatterEnergy S x a b (k p.1) p.2 else 0))

theorem true_dirac_particle_hole_gap (S : SpectralPort ι) (x a b : ℝ) (k : κ→ℝ)
    (p h : K) :
    finiteDiracSeaExcitationEnergy S x a b k (DressedFiniteSea.particleHole K p h)=
      actualMountMatterEnergy S x a b (k p.1) p.2+
        actualMountMatterEnergy S x a b (k h.1) h.2 := by
  let e : K→ℝ := fun i => actualMountMatterEnergy S x a b (k i.1) i.2
  have hp (i : K) : (DressedFiniteSea.particleHole K p h (Sum.inl i)=true) ↔ i=p := by
    unfold DressedFiniteSea.particleHole
    by_cases hi:i=p
    · subst i
      simp only [Function.update_self,eq_self]
    · rw [Function.update_of_ne (Sum.inl_injective.ne hi),
        Function.update_of_ne (by simp : (Sum.inl i : Site)≠Sum.inr h)]
      change (false=true) ↔ i=p
      simp [hi]
  have hh (i : K) : (DressedFiniteSea.particleHole K p h (Sum.inr i)=false) ↔ i=h := by
    unfold DressedFiniteSea.particleHole
    rw [Function.update_of_ne (by simp : (Sum.inr i : Site)≠Sum.inl p)]
    by_cases hi:i=h
    · subst i
      simp only [Function.update_self,eq_self]
    · rw [Function.update_of_ne (Sum.inr_injective.ne hi)]
      change (true=false) ↔ i=h
      simp [hi]
  change (∑ i, ((if DressedFiniteSea.particleHole K p h (.inl i)=true then e i else 0)+
    (if DressedFiniteSea.particleHole K p h (.inr i)=false then e i else 0)))=e p+e h
  simp_rw [hp,hh]
  simp [Finset.sum_add_distrib]

#print axioms actual_dirac_mount_insertion_on_true_product_vacuum
#print axioms true_dirac_particle_hole_gap
end SAQG.Full.Dynamics
