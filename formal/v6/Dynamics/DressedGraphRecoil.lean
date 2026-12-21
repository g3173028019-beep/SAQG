import Dynamics.DressedDiracMountGraph
import Dynamics.DressedFiniteSidebands

/-! Finite list of the actual vacuum-to-excitation matrix elements
feeding the source's finite recoil identity. Exhaustive for the
quadratic mounted graph: the oscillator bound is a consequence of the
literal vertex, not a cutoff imposed on the free oscillator. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum DressedMountFock
open scoped Matrix
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => (ι×Copy)
local notation "K" => (κ×M)

def ActualBoundedMountNumber (α : Type*) [Fintype α] :=
  {f : α→Fin 3 // quanta (fun i=> (f i).val)≤2}

instance boundedNaturalMountFintype {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype (ActualBoundedMountNumber α) :=
  inferInstanceAs (Fintype {f : α→Fin 3 // quanta (fun i=> (f i).val)≤2})

def actualMountBoundedOccupation {α : Type*} [Fintype α]
    (n : ActualBoundedMountNumber α) : Occupation α := fun i => (n.1 i).val

theorem actual_mount_number_bound_is_exhaustive
    {α : Type*} [Fintype α] [DecidableEq α] (n : Occupation α) (hn : quanta n≤2) :
    ∃! m : ActualBoundedMountNumber α, actualMountBoundedOccupation m=n := by
  have ht (i : α) : n i<3 := by
    have hi : n i≤quanta n :=
      Finset.single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  refine ⟨⟨fun i=>⟨n i,ht i⟩,hn⟩,rfl,?_⟩
  intro m hm
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact congrFun hm i

abbrev ActualMountSidebandLabel (κ ι : Type*) [Fintype ι] :=
  (Bool×κ×(ι×Copy)×(ι×Copy))×ActualBoundedMountNumber (OctetMountIndex ι)

def actualMountVacuumSideband (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) (p : ActualMountSidebandLabel κ ι) : ℂ :=
  if p.1.1 then
    actualDiracPairSidebandState S x a b I Ω k ord p.1.2.1 p.1.2.2.1 p.1.2.2.2
      (actualMountBoundedOccupation p.2)
  else
    actualScalarPairSidebandState S x a b I Ω k p.1.2.1 p.1.2.2.1 p.1.2.2.2
      (actualMountBoundedOccupation p.2)

def actualMountVacuumSidebandWeight (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) (p : ActualMountSidebandLabel κ ι) : ℝ :=
  ‖actualMountVacuumSideband S x a b I Ω k ord p‖^2

def actualMountVacuumSidebandGap (S : SpectralPort ι) (x a b : ℝ) (k : κ→ℝ)
    (p : ActualMountSidebandLabel κ ι) : ℝ :=
  actualScalarPairGap S x a b (k p.1.2.1) p.1.2.2.1 p.1.2.2.2

def actualMountVacuumSidebandEnergy (Ω : ℝ) (p : ActualMountSidebandLabel κ ι) : ℝ :=
  (quanta (actualMountBoundedOccupation p.2):ℝ)*Ω

def actualScalarMatterOccupationEnergy (S : SpectralPort ι) (x a b : ℝ) (k : κ→ℝ)
    (n : Occupation (K⊕K)) : ℝ :=
  ∑ p : K, ((n (.inl p):ℝ)+(n (.inr p):ℝ))*actualMountMatterEnergy S x a b (k p.1) p.2

theorem actual_scalar_pair_true_number_energy (S : SpectralPort ι) (x a b : ℝ) (k : κ→ℝ)
    (t : κ) (i j : M) :
    actualScalarMatterOccupationEnergy S x a b k (oneQuantum (Sum.inl (t,i))+
      oneQuantum (Sum.inr (t,j)))=actualScalarPairGap S x a b (k t) i j := by
  simp only [actualScalarMatterOccupationEnergy,actualScalarPairGap,oneQuantum,Pi.add_apply,
    Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,ite_false,zero_add,add_zero]
  push_cast
  simp only [add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem original_same_graph_sideband_recoil (S : SpectralPort ι) (x a b I Ω : ℝ)
    (hΩ : 0<Ω) (k : κ→ℝ) (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) :
    let d := actualMountVacuumSidebandGap S x a b k
    let e := actualMountVacuumSidebandEnergy (κ:=κ) (ι:=ι) Ω
    let w := actualMountVacuumSidebandWeight S x a b I Ω k ord
    2*(∑ j, w j/d j)-2*(∑ j, w j/(d j+e j))=DressedSidebands.staticCost d e w ∧
    0≤DressedSidebands.staticCost d e w := by
  intro d e w
  have hd (j : ActualMountSidebandLabel κ ι) : 0<d j :=
    actual_scalar_graph_pair_gap_positive S x a b (k j.1.2.1) j.1.2.2.1 j.1.2.2.2
  have he (j : ActualMountSidebandLabel κ ι) : 0≤e j :=
    mul_nonneg (Nat.cast_nonneg _) hΩ.le
  have hw (j : ActualMountSidebandLabel κ ι) : 0≤w j := sq_nonneg _
  exact ⟨DressedSidebands.exact_static_recoil d e w hd he,
    DressedSidebands.staticCost_nonnegative d e w hd he hw⟩

theorem actual_signed_frame_contact_has_no_higher_ground_sideband
    (S : SpectralPort ι) (x a b I Ω : ℝ) (i j : M)
    (n : Occupation (OctetMountIndex ι)) (hn : 2<quanta n) :
    actualMountContactInSignedFrame S x a b (varianceScale I Ω) i j vacuum n=0 := by
  let ev : State (OctetMountIndex ι) →ₗ[ℂ] ℂ := Finsupp.lapply n
  change ev (actualMountContactInSignedFrame S x a b (varianceScale I Ω) i j vacuum)=0
  simp only [actualMountContactInSignedFrame,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,
    LinearMap.map_smul,ev,Finsupp.lapply_apply,
    literal_loaded_contact_no_higher_sideband _ _ _ _ _ _ _ _ _ hn,smul_zero,Finset.sum_const_zero]

theorem actual_scalar_graph_has_no_higher_ground_sideband
    (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ) (t : κ) (i j : M)
    (n : Occupation (OctetMountIndex ι)) (hn : 2<quanta n) :
    actualScalarPairSidebandState S x a b I Ω k t i j n=0 := by
  simp only [actualScalarPairSidebandState,Finsupp.smul_apply,
    actual_signed_frame_contact_has_no_higher_ground_sideband _ _ _ _ _ _ _ _ _ hn,
    smul_zero]

theorem actual_dirac_graph_has_no_higher_ground_sideband
    (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) (t : κ) (p h : M)
    (n : Occupation (OctetMountIndex ι)) (hn : 2<quanta n) :
    actualDiracPairSidebandState S x a b I Ω k ord t p h n=0 := by
  simp only [actualDiracPairSidebandState,Finsupp.smul_apply,
    actual_signed_frame_contact_has_no_higher_ground_sideband _ _ _ _ _ _ _ _ _ hn,
    smul_zero]

#print axioms actual_mount_number_bound_is_exhaustive
#print axioms actual_scalar_pair_true_number_energy
#print axioms original_same_graph_sideband_recoil
#print axioms actual_scalar_graph_has_no_higher_ground_sideband
#print axioms actual_dirac_graph_has_no_higher_ground_sideband
end SAQG.Full.Dynamics
