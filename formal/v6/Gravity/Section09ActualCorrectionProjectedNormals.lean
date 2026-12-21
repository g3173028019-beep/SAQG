import Gravity.MaterialActualMissingNormal
import Gravity.MaterialActualMetricTangentReadback
import Gravity.MaterialSmoothCofactorArray

/-! A varying normal frame with no derivative or tame field assigned
by fiat: project the fixed registered ambient reference directions
by the actual inverse first-form Gram. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
open Set Matrix
open scoped BigOperators ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)

def nativeCorrectionTangentGram (κ : ℝ) (V : Fin 4→Tangent) : MaterialSmallMatrix :=
  Matrix.of fun i j=>targetPair κ (V j) (V i)

def nativeCorrectionNormalProjection (κ : ℝ) (V : Fin 4→Tangent) (N : Tangent) : Tangent :=
  N-∑ i, (((nativeCorrectionTangentGram κ V)⁻¹) *ᵥ (fun j=>targetPair κ N (V j))) i • V i

theorem original_native_correction_projection_is_normal
    (κ : ℝ) (V : Fin 4→Tangent) (N : Tangent)
    (hG : (nativeCorrectionTangentGram κ V).det≠0) (i : Fin 4) :
    targetPair κ (nativeCorrectionNormalProjection κ V N) (V i)=0 := by
  let G := nativeCorrectionTangentGram κ V
  let f := fun j=>targetPair κ N (V j)
  let u := G⁻¹ *ᵥ f
  have H : G *ᵥ u=f := by
    rw [show u=G⁻¹ *ᵥ f from rfl,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG),one_mulVec]
  let L := targetLowering κ (V i)
  change L (N-∑ j,u j • V j)=0
  rw [map_sub,map_sum]
  simp only [map_smul,smul_eq_mul]
  change f i - (∑ j,u j * G i j)=0
  simp only [mul_comm (u _) (G _ _)]
  change f i - (G *ᵥ u) i=0
  rw [H,sub_self]

theorem original_native_correction_projection_fixes_registered_normal
    (κ : ℝ) (V : Fin 4→Tangent) (N : Tangent) (hN : ∀ i,targetPair κ N (V i)=0) :
    nativeCorrectionNormalProjection κ V N=N := by
  unfold nativeCorrectionNormalProjection
  rw [show (fun j=>targetPair κ N (V j))=0 from funext hN]
  simp

private theorem compact_skewLinear_sub (A B : M3) (hA : skewTraceless A) (hB : skewTraceless B) :
    skewTraceless (A-B) := by
  constructor
  · simp only [Matrix.conjTranspose_sub,hA.1,hB.1]
    abel
  · simp [Matrix.trace_sub,hA.2,hB.2]

private theorem compact_skewLinear_smul (a : ℝ) (A : M3) (hA : skewTraceless A) :
    skewTraceless (a • A) := by
  constructor
  · rw [real_smul_matrix,Matrix.conjTranspose_smul,hA.1]
    simp only [Complex.star_def,Complex.conj_ofReal,smul_neg]
  · simp [Matrix.trace_smul,hA.2]

private theorem compact_skewLinear_sum (s : Finset (Fin 4)) (F : Fin 4→M3)
    (h : ∀ i∈s, skewTraceless (F i)) : skewTraceless (∑ i∈s,F i) := by
  induction s using Finset.induction_on with
  | empty => simp [skewTraceless]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have I := h i (Finset.mem_insert_self _ _)
    have J := ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))
    constructor
    · rw [Matrix.conjTranspose_add,I.1,J.1,neg_add]
    · simp only [Matrix.trace_add,I.2,J.2,add_zero]

theorem original_native_correction_projection_keeps_physical_compact_factor
    (κ : ℝ) (V : Fin 4→Tangent) (N : Tangent)
    (hV : ∀ i,skewTraceless (V i).2) (hN : skewTraceless N.2) :
    skewTraceless (nativeCorrectionNormalProjection κ V N).2 := by
  let u := (nativeCorrectionTangentGram κ V)⁻¹ *ᵥ (fun j=>targetPair κ N (V j))
  have E : (∑ j,u j • V j).2 = ∑ j,u j • (V j).2 :=
    by exact map_sum (LinearMap.snd ℝ Laboratory M3) (fun j : Fin 4=>u j • V j) Finset.univ
  change skewTraceless (N.2-(∑ j,u j • V j).2)
  rw [E]
  exact compact_skewLinear_sub _ _ hN
    (compact_skewLinear_sum _ _ (fun i _=>compact_skewLinear_smul _ _ (hV i)))

def nativeCorrectionPhysicalNormals {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (d : Fin 4→H) (R : Fin 9→Tangent)
    (q : H) (j : Fin 9) : Tangent :=
  nativeCorrectionNormalProjection κ (fun i=>targetVelocity F U Ui (d i) q) (R j)

theorem original_native_correction_physical_normals
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (d : Fin 4→H) (R : Fin 9→Tangent)
    (q : H) (hG : (actualMaterialGramArray κ F U Ui d q).det≠0) :
    ∀ j i, targetPair κ (nativeCorrectionPhysicalNormals κ F U Ui d R q j)
      (targetVelocity F U Ui (d i) q)=0 := by
  have E : nativeCorrectionTangentGram κ (fun i=>targetVelocity F U Ui (d i) q) =
      actualMaterialGramArray κ F U Ui d q := by
    apply Matrix.ext
    intro i j
    exact targetPair_symm κ _ _
  intro j i
  apply original_native_correction_projection_is_normal
  rwa [E]

#print axioms original_native_correction_projection_is_normal
#print axioms original_native_correction_projection_fixes_registered_normal
#print axioms original_native_correction_projection_keeps_physical_compact_factor
#print axioms original_native_correction_physical_normals
end SAQG.Sections.Gravity.MaterialGramConnection
