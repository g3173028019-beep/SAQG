import Dynamics.DoubleArmCoreRayleigh
import Dynamics.DoubleArmNumberTail

/-! Read and embed the actual finite polarized number prefix. The
projection identity and quantitative energy-tail inequality are in
the physical magnetic norm, as needed by finite first-level min–max. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1700000

def physicalPrefixEmbed (N L : ℕ) : (Fin L→ℝ) →ₗ[ℝ] State N where
  toFun f := ∑ i : Fin L,(f i) • rotatedNaturalState N i.val
  map_add' f g := by
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' t f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,smul_smul]

def physicalPrefixRead (N L : ℕ) (h : L ≤ N+1) : State N →ₗ[ℝ] (Fin L→ℝ) where
  toFun v i := polarizedNumberCoordinates N v ⟨i.val,i.isLt.trans_le h⟩
  map_add' v w := by
    funext i
    simp only [polarizedNumberCoordinates,Matrix.mulVec_add,Pi.add_apply]
  map_smul' t v := by
    funext i
    simp only [polarizedNumberCoordinates,Matrix.mulVec_smul,Pi.smul_apply,RingHom.id_apply]

private theorem physical_natural_state_of_prefix (N L : ℕ) (h : L ≤ N+1) (i : Fin L) :
    rotatedNaturalState N i.val=rotatedUnitState N ⟨i.val,i.isLt.trans_le h⟩ := by
  unfold rotatedNaturalState
  rw [dite_eq_left (i.isLt.trans_le h)]

theorem physical_read_is_actual_column_dot (N L : ℕ) (h : L ≤ N+1) (v : State N) (i : Fin L) :
    physicalPrefixRead N L h v i = v⬝ᵥrotatedNaturalState N i.val := by
  rw [physical_natural_state_of_prefix N L h i,dotProduct_comm]
  rfl

theorem prefix_embed_actual_dot (N L : ℕ) (h : L ≤ N) (f : Fin L→ℝ) (i : Fin L) :
    physicalPrefixEmbed N L f ⬝ᵥ rotatedNaturalState N i.val=f i := by
  change (∑ k : Fin L,f k • rotatedNaturalState N k.val)⬝ᵥrotatedNaturalState N i.val=_
  rw [sum_dotProduct]
  classical
  rw [Finset.sum_eq_single i]
  · rw [smul_dotProduct,smul_eq_mul,physical_natural_state_of_prefix N L (by omega) i]
    change f i*normSq (rotatedUnitState N ⟨i.val,by omega⟩)=_
    rw [rotatedUnitState_unit_low N _ (i.isLt.trans_le h),mul_one]
  · intro k _ hk
    rw [smul_dotProduct,smul_eq_mul,physical_natural_state_of_prefix N L (by omega) k,
      physical_natural_state_of_prefix N L (by omega) i]
    have hn : (⟨k.val,by omega⟩ : Fin (N+1))≠⟨i.val,by omega⟩ :=
      fun e=>hk (Fin.ext (congrArg (fun r : Fin (N+1)=>r.val) e))
    rw [rotatedUnitState_distinct_orthogonal N _ _ hn,mul_zero]
  · simp

theorem actual_prefix_embed_norm (N L : ℕ) (h : L ≤ N) (f : Fin L→ℝ) :
    normSq (physicalPrefixEmbed N L f)=∑ i : Fin L,(f i)^2 := by
  change physicalPrefixEmbed N L f⬝ᵥ(∑ i : Fin L,f i • rotatedNaturalState N i.val)=_
  rw [dotProduct_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [dotProduct_smul,smul_eq_mul,prefix_embed_actual_dot N L h f i,pow_two]

theorem physical_prefix_embed_injective (N L : ℕ) (h : L ≤ N) :
    Function.Injective (physicalPrefixEmbed N L) := by
  intro f g hf
  funext i
  rw [← prefix_embed_actual_dot N L h f i,hf,prefix_embed_actual_dot N L h g i]

theorem physical_prefix_projection_identity (N L : ℕ) (h : L ≤ N) (v : State N) :
    let cut := physicalPrefixRead N L (by omega)
    v⬝ᵥ(physicalPrefixEmbed N L (cut v))=normSq (physicalPrefixEmbed N L (cut v)) := by
  intro cut
  rw [actual_prefix_embed_norm N L h]
  change v⬝ᵥ(∑ i : Fin L, (cut v i) • rotatedNaturalState N i.val)=_
  rw [dotProduct_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [dotProduct_smul,smul_eq_mul,← physical_read_is_actual_column_dot N L (by omega) v i,pow_two]

private theorem actual_prefix_square_is_filtered_sum (N L : ℕ) (h : L ≤ N)
    (v : State N) :
    normSq (physicalPrefixEmbed N L (physicalPrefixRead N L (by omega) v)) =
      ∑ i ∈ (Finset.univ : Finset (Fin (N+1))).filter (fun i=>i.val<L),
        (polarizedNumberCoordinates N v i)^2 := by
  rw [actual_prefix_embed_norm N L h]
  apply Finset.sum_bij (fun i _=> (⟨i.val,by omega⟩ : Fin (N+1)))
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩
  · intro i hi j hj e
    exact Fin.ext (congrArg (fun r : Fin (N+1)=>r.val) e)
  · intro i hi
    exact ⟨⟨i.val,(Finset.mem_filter.mp hi).2⟩,Finset.mem_univ _,Fin.ext rfl⟩
  · intro i _
    rfl

theorem actual_physical_prefix_energy_mass (P : GuideSupport) (N K : ℕ)
    (ν L X a b d ħ Ω E : ℝ) (v : State N)
    (hN : 0 < N) (hk : 0 < K) (hKN : K ≤ N)
    (hν : 0 ≤ ν) (hL : 0 ≤ L) (hX : 0 < X)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hħ : 0 < ħ) (hΩ : 0 < Ω)
    (hg : ∀ j ∈ P.levels,d ≤ j.mass^2)
    (hE : energy (loadHamiltonian P N ν L X a b ħ Ω) v≤E) :
    normSq v-E/(ħ*Ω*(K:ℝ))≤normSq
      (physicalPrefixEmbed N K (physicalPrefixRead N K (by omega) v)) := by
  let A := polarizedSpinMatrix N
  have hA : Aᵀ*A=1 := polarizedSpinMatrix_orthogonal N hN
  have hA' : A*Aᵀ=1 := mul_eq_one_comm.mp hA
  have hNorm : normSq (polarizedNumberCoordinates N v)=normSq v := by
    have H := Matrix.dotProduct_transpose_mulVec Aᵀ v (Aᵀ *ᵥ v)
    rw [Matrix.transpose_transpose,Matrix.mulVec_mulVec,hA',Matrix.one_mulVec] at H
    exact H.symm
  have hSq : (∑ i : Fin (N+1),(polarizedNumberCoordinates N v i)^2)=normSq v := by
    simp only [pow_two]
    exact hNorm
  have ht := actual_finite_polarized_number_tail P N K ν L X a b d ħ Ω E v hN hk
    hν hL hX ha hb hd hħ hΩ hg hE
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin (N+1)=>i.val<K)] at hSq
  simp only [not_lt] at hSq
  rw [actual_prefix_square_is_filtered_sum N K hKN]
  linarith only [ht,hSq]

#print axioms physical_prefix_projection_identity
#print axioms physical_prefix_embed_injective
#print axioms actual_physical_prefix_energy_mass
end SAQG.Full.Dynamics.DoubleArm
