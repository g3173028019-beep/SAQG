import Dynamics.DoubleArmPhysicalPrefix
import Dynamics.DoubleArmPhysicalSkewLadder
import Dynamics.DoubleArmFiniteSqueezeAdjoint
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Actual squeezed creation sends the physical number prefix K to
the next prefix, and its finite image has codimension one under the
strict finite lower coercivity factor. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1800000

def originalMatrixLinear {N : ℕ} (A : RealLoad N) : State N→ₗ[ℝ] State N where
  toFun v := A *ᵥ v
  map_add' u v := Matrix.mulVec_add A u v
  map_smul' c u := Matrix.mulVec_smul A c u

def physicalTruncatedCreation (N K : ℕ) (hK : K+2 ≤ N) (s : ℝ) :
    (Fin (K+1)→ℝ) →ₗ[ℝ] (Fin (K+2)→ℝ) :=
  (physicalPrefixRead N (K+2) (by omega)).comp
    ((originalMatrixLinear (normalizedPhysicalSqueeze N s)ᵀ).comp (physicalPrefixEmbed N (K+1)))

private theorem rotated_natural_eq_unit (N k : ℕ) (h : k < N+1) :
    rotatedNaturalState N k=rotatedUnitState N ⟨k,h⟩ := by
  unfold rotatedNaturalState
  rw [dite_eq_left h]

private theorem natural_column_mem_prefix (N L k : ℕ) (hk : k < L) :
    rotatedNaturalState N k ∈ LinearMap.range (physicalPrefixEmbed N L) := by
  classical
  let i : Fin L := ⟨k,hk⟩
  let f : Fin L→ℝ := Pi.single i 1
  refine ⟨f,?_⟩
  change (∑ j : Fin L, (f j) • rotatedNaturalState N j.val)=_
  rw [Finset.sum_eq_single i]
  · simp [f,i]
  · intro j _ hj
    simp [f,Pi.single_apply,hj]
  · simp

private theorem original_squeezed_adjoint_column_in_prefix (N K k : ℕ)
    (hK : K+2 ≤ N) (hk : k < K+1) (s : ℝ) :
    (normalizedPhysicalSqueeze N s)ᵀ *ᵥ rotatedNaturalState N k ∈
      LinearMap.range (physicalPrefixEmbed N (K+2)) := by
  let R := LinearMap.range (physicalPrefixEmbed N (K+2))
  let U := rotatedNaturalState N
  let Q := rescaledPhysicalSpinThree N
  let Z := spinThree N
  let J := rescaledPhysicalSkew N
  let C := skewMagneticSpin N
  let j := spinJ N
  have hN : 0 < N := by omega
  have hj : 0 < j := spinJ_pos hN
  have hj' : 0 < Real.sqrt j := Real.sqrt_pos.2 hj
  have hZ : Z= (Real.sqrt j) • Q := by
    change Z=(Real.sqrt j) • ((Real.sqrt j)⁻¹ • Z)
    rw [smul_smul,mul_inv_cancel₀ hj'.ne',one_smul]
  have hC : C=(Real.sqrt j) • J := by
    change C=(Real.sqrt j) • ((Real.sqrt j)⁻¹ • C)
    rw [smul_smul,mul_inv_cancel₀ hj'.ne',one_smul]
  have hw (k : ℕ) (hk' : k < K+2) : U k∈R := natural_column_mem_prefix N (K+2) k hk'
  have hBoth : Q *ᵥ U k∈R ∧ J *ᵥ U k∈R := by
    by_cases h : k=0
    · subst k
      have hU0 : U 0=rotatedUnitState N 0 := rotated_natural_eq_unit N 0 (by omega)
      have hU1 := rotated_natural_eq_unit N 1 (by omega)
      have H := actual_low_rotated_ladder_vacuum N hN
      have H' := actual_rescaled_skew_ladder_vacuum N hN
      change Q *ᵥ rotatedUnitState N 0= -(rescaledSchwingerHopping N 0 • rotatedUnitState N ⟨1,by omega⟩) at H
      change J *ᵥ rotatedUnitState N 0=rescaledSchwingerHopping N 0 • rotatedUnitState N ⟨1,by omega⟩ at H'
      rw [hU0,H,H',← hU1]
      exact ⟨R.neg_mem (R.smul_mem _ (hw 1 (by omega))),R.smul_mem _ (hw 1 (by omega))⟩
    · let i : Fin (N+1) := ⟨k,by omega⟩
      have H := actual_low_rotated_ladder N i (by change 0 < k; omega) (by change k < N; omega)
      have H' := actual_rescaled_skew_ladder_interior N i (by change 0 < k; omega) (by change k < N; omega)
      change Q *ᵥ rotatedUnitState N i =
        -(rescaledSchwingerHopping N (k-1) • rotatedUnitState N ⟨k-1,by omega⟩+
          rescaledSchwingerHopping N k • rotatedUnitState N ⟨k+1,by omega⟩) at H
      change J *ᵥ rotatedUnitState N i =
        -(rescaledSchwingerHopping N (k-1) • rotatedUnitState N ⟨k-1,by omega⟩)+
          rescaledSchwingerHopping N k • rotatedUnitState N ⟨k+1,by omega⟩ at H'
      change Q *ᵥ rotatedNaturalState N k∈R ∧ J *ᵥ rotatedNaturalState N k∈R
      rw [rotated_natural_eq_unit N k i.isLt,H,H',← rotated_natural_eq_unit N (k-1) (by omega),
        ← rotated_natural_eq_unit N (k+1) (by omega)]
      have left := R.smul_mem (rescaledSchwingerHopping N (k-1)) (hw (k-1) (by omega))
      have right := R.smul_mem (rescaledSchwingerHopping N k) (hw (k+1) (by omega))
      exact ⟨R.neg_mem (R.add_mem left right),R.add_mem (R.neg_mem left) right⟩
  have hZt : Zᵀ=Z := by simp [Z,spinThree]
  have hCt : Cᵀ= -C := skewMagneticSpin_transpose N
  unfold normalizedPhysicalSqueeze physicalMagneticSqueeze
  change (((Real.sqrt (2*j))⁻¹) • (s • Z+s⁻¹ • C))ᵀ *ᵥ U k∈R
  rw [Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,hZt,hCt,
    smul_neg,← sub_eq_add_neg,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
    hZ,hC,Matrix.smul_mulVec,Matrix.smul_mulVec]
  exact R.smul_mem _ (R.sub_mem (R.smul_mem _ (R.smul_mem _ hBoth.1)) (R.smul_mem _ (R.smul_mem _ hBoth.2)))

theorem actual_prefix_creation_image (N K : ℕ) (hK : K+2 ≤ N) (s : ℝ) (f : Fin (K+1)→ℝ) :
    physicalPrefixEmbed N (K+2) (physicalTruncatedCreation N K hK s f) =
      (normalizedPhysicalSqueeze N s)ᵀ *ᵥ physicalPrefixEmbed N (K+1) f := by
  let A := originalMatrixLinear (normalizedPhysicalSqueeze N s)ᵀ
  let P := physicalPrefixEmbed N (K+2)
  let Q := physicalPrefixRead N (K+2) (by omega)
  have hRange : A (physicalPrefixEmbed N (K+1) f) ∈ LinearMap.range P := by
    change A (∑ i : Fin (K+1), (f i) • rotatedNaturalState N i.val) ∈ LinearMap.range P
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _=>?_
    rw [map_smul]
    exact (LinearMap.range P).smul_mem _ (original_squeezed_adjoint_column_in_prefix N K i.val hK i.isLt s)
  obtain ⟨g,hg⟩ := hRange
  have hQP : Q (P g)=g := by
    funext i
    unfold Q P
    rw [physical_read_is_actual_column_dot,prefix_embed_actual_dot N (K+2) hK g i]
  change P (Q (A (physicalPrefixEmbed N (K+1) f)))=A (physicalPrefixEmbed N (K+1) f)
  rw [← hg,hQP]

theorem actual_prefix_has_no_high_coordinates (N K : ℕ) (hK : K+2 ≤ N) (f : Fin (K+1)→ℝ) :
    ∀ i : Fin (N+1), K < i.val →
      polarizedNumberCoordinates N (physicalPrefixEmbed N (K+1) f) i=0 := by
  intro i hi
  let v := physicalPrefixEmbed N (K+1) f
  have h : polarizedNumberCoordinates N v i = v⬝ᵥrotatedUnitState N i := by
    rw [dotProduct_comm]
    rfl
  rw [h]
  change (∑ k : Fin (K+1),f k • rotatedNaturalState N k.val)⬝ᵥrotatedUnitState N i=_
  rw [sum_dotProduct]
  apply Finset.sum_eq_zero
  intro k _
  rw [smul_dotProduct,smul_eq_mul,rotated_natural_eq_unit N k.val (by have := k.isLt; omega)]
  have hn : (⟨k.val,by have := k.isLt; omega⟩ : Fin (N+1))≠i := by
    intro e
    have H := congrArg (fun r : Fin (N+1)=>r.val) e
    change k.val=i.val at H
    have hk := k.isLt
    omega
  rw [rotatedUnitState_distinct_orthogonal N _ _ hn,mul_zero]

theorem actual_truncated_creation_codimension_one (N K : ℕ) (hK : K+2 ≤ N)
    (hκ : (K:ℝ) < spinJ N) (s : ℝ) (hs : s≠0) :
    Module.finrank ℝ (Fin (K+2)→ℝ) ≤ 
      Module.finrank ℝ (LinearMap.range (physicalTruncatedCreation N K hK s))+1 := by
  let C := physicalTruncatedCreation N K hK s
  let P := physicalPrefixEmbed N (K+1)
  have hN : 0 < N := by omega
  have hj := spinJ_pos hN
  have hκ' : 0 < 1-(K:ℝ)/spinJ N :=
    sub_pos.2 ((div_lt_one hj).2 hκ)
  have hCi : Function.Injective C := by
    intro f g hfg
    have hCz : C (f-g)=0 := by rw [map_sub,hfg,sub_self]
    have hz := actual_prefix_creation_image N K hK s (f-g)
    change physicalPrefixEmbed N (K+2) (C (f-g))=(normalizedPhysicalSqueeze N s)ᵀ *ᵥ P (f-g) at hz
    rw [hCz,map_zero] at hz
    have h := actual_creation_coercive_on_exact_finite_low_number_prefix N K hN s hs (P (f-g))
      (actual_prefix_has_no_high_coordinates N K hK (f-g))
    rw [← hz,show normSq (0:State N)=0 by simp [normSq]] at h
    have hZero : normSq (P (f-g))=0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h hκ') (normSq_nonneg _)
    have hPz : P (f-g)=0 := normSq_eq_zero.mp hZero
    have hPi := physical_prefix_embed_injective N (K+1) (by omega)
    exact sub_eq_zero.mp (hPi (by rw [hPz,map_zero]))
  rw [LinearMap.finrank_range_of_inj hCi,Module.finrank_fin_fun,Module.finrank_fin_fun]

#print axioms actual_prefix_creation_image
#print axioms actual_truncated_creation_codimension_one
end SAQG.Full.Dynamics.DoubleArm
