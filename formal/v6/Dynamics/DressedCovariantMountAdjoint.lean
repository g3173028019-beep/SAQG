import Dynamics.DressedCovariantFockOperator

/-! Hermiticity of the charged positive-frame oscillator entries on
the actual finite-support number core. This is an algebraic adjoint
identity, not a claim about any unbounded self-adjoint closure. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum DressedMountFock
open scoped Matrix
set_option maxHeartbeats 1100000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => (ι×Copy)
local notation "Mount" => State (OctetMountIndex ι)

private theorem covariant_ket_symmetric_entry
    {α : Type*} [Fintype α] [DecidableEq α] (n m : Occupation α) :
    ket n m=star (ket m n) := by
  by_cases h : n=m
  · subst m; simp [ket]
  · simp [ket,Finsupp.single_apply,h,Ne.symm h]

theorem actual_mount_position_entry_self_adjoint (V : Matrix M Copy ℝ) (σ : ℝ)
    (i : M) (c : Copy) :
    EntryAdjoint (physicalMountCoordinate V σ i c) (physicalMountCoordinate V σ i c) := by
  intro n m
  have hK := covariant_ket_symmetric_entry n m
  have hQ := actual_coordinate_transpose σ (i,c) n m
  simp only [physicalMountCoordinate,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  rw [hK,hQ,star_add,star_mul,show star (V i c:ℂ)=(V i c:ℂ) by simp [Complex.star_def]]
  ring

private theorem covariant_entryAdjoint_sum {α L : Type*} [Fintype α] [DecidableEq α]
    [Fintype L] (F G : L → Module.End ℂ (State α))
    (h : ∀ u, EntryAdjoint (F u) (G u)) :
    EntryAdjoint (∑ u,F u) (∑ u,G u) := by
  intro n m
  let en : State α →ₗ[ℂ] ℂ := Finsupp.lapply n
  let em : State α →ₗ[ℂ] ℂ := Finsupp.lapply m
  change em ((∑ u,F u) (ket n))=star (en ((∑ u,G u) (ket m)))
  simp only [LinearMap.sum_apply,map_sum,star_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact h u n m

private theorem covariant_entryAdjoint_ofReal_smul {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Module.End ℂ (State α)) (r : ℝ) (h : EntryAdjoint A B) :
    EntryAdjoint ((r:ℂ) • A) ((r:ℂ) • B) := by
  intro n m
  simp only [LinearMap.smul_apply,Finsupp.smul_apply,smul_eq_mul]
  rw [h n m,star_mul,show star (r:ℂ)=(r:ℂ) by simp [Complex.star_def]]
  exact mul_comm _ _

theorem actual_mount_unsigned_gram_entry_adjoint (V : Matrix M Copy ℝ) (σ : ℝ)
    (i j : M) :
    EntryAdjoint (physicalMountUnsignedGram V σ i j) (physicalMountUnsignedGram V σ j i) := by
  unfold physicalMountUnsignedGram
  exact covariant_entryAdjoint_sum _ _ (fun c =>
    entryAdjoint_comp _ _ _ _ (actual_mount_position_entry_self_adjoint V σ i c)
      (actual_mount_position_entry_self_adjoint V σ j c))

theorem actual_covariant_gram_frame_entry_adjoint (S : SpectralPort ι) (x a b σ : ℝ)
    (i j : M) :
    EntryAdjoint (actualCovariantMountGramInFrame S x a b σ i j)
      (actualCovariantMountGramInFrame S x a b σ j i) := by
  let U := actualCovariantBodyFrame S x a b
  let V := actualDressedOctetPort S x a b
  let g := physicalMountUnsignedGram V σ
  let A := fun (u v : M) => ((U u i:ℂ)*(U v j:ℂ)) • g u v
  let B := fun (u v : M) => ((U u i:ℂ)*(U v j:ℂ)) • g v u
  have h : EntryAdjoint (∑ u,∑ v,A u v) (∑ u,∑ v,B u v) := by
    apply covariant_entryAdjoint_sum
    intro u
    apply covariant_entryAdjoint_sum
    intro v
    unfold A B
    rw [← Complex.ofReal_mul]
    exact covariant_entryAdjoint_ofReal_smul _ _ _ (actual_mount_unsigned_gram_entry_adjoint V σ u v)
  have he : (∑ u,∑ v,B u v)=actualCovariantMountGramInFrame S x a b σ j i := by
    rw [Finset.sum_comm]
    unfold actualCovariantMountGramInFrame
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    unfold B g U V
    rw [mul_comm ((actualCovariantBodyFrame S x a b u i:ℝ):ℂ)]
  rw [← he]
  exact h

theorem actual_covariant_mount_operator_entry_adjoint (S : SpectralPort ι)
    (x a b σ : ℝ) (i j : M) :
    EntryAdjoint (actualCovariantMountOperator S x a b σ i j)
      (actualCovariantMountOperator S x a b σ j i) := by
  unfold actualCovariantMountOperator
  dsimp only
  rw [add_comm (actualCovariantBodyMass S x a b j) (actualCovariantBodyMass S x a b i)]
  exact covariant_entryAdjoint_ofReal_smul _ _ _
    (actual_covariant_gram_frame_entry_adjoint S x a b σ i j)

#print axioms actual_mount_position_entry_self_adjoint
#print axioms actual_mount_unsigned_gram_entry_adjoint
#print axioms actual_covariant_mount_operator_entry_adjoint
end SAQG.Full.Dynamics
