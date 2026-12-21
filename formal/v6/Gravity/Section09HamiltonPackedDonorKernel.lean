import Gravity.Section09HamiltonPackedDonorLinear
import Gravity.Section09ActualCorrectionFiniteExpansion

/-! Literal finite differential kernel in the native prepared forcing.
At an active site the exact original material and axial readouts are
finite sums of smooth coefficient times ordered forcing jets of order
at most three. Angular trivialization is applied only in the output
packing; it does not differentiate the fixed input angle in the solve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open MaterialLinearExpression
namespace ValidPackedDonor
variable {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]

def nativeMaterialRowExpr (D : ValidPackedDonor) (j : HamiltonCoord) : NativeCorrectionExpr MovingInput :=
  actualMovingRegisteredCorrectionXExpression D.L.p D.L.X D.L.d D.L.N (fun _=>1)
    (((LinearMap.proj j).comp (packedMaterialLinear 0)).toContinuousLinearMap)

def nativeAxialRowExpr (D : ValidPackedDonor) (i : Fin 4) : NativeCorrectionExpr MovingInput :=
  actualMovingRegisteredCorrectionAxialExpression D.L.p D.L.X D.L.d D.L.N (fun _=>1) i

private theorem actualPreparedSlotsSmooth (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) :
    ∀ j,ContDiffOn ℝ ∞ (actualMovingCorrectionSlots (D.H T k) (D.M T k) j) D.region := by
  intro j
  cases j with
  | none => exact (D.Msmooth T k).contDiffOn
  | some j => exact fun q _=>(D.Hsmooth T k q j.1 j.2).contDiffWithinAt

/-- Both physical readouts are the actual finite coefficient/forcing
table at the same prepared input, including every differentiated
coefficient term. This is the low-order kernel before the cover move. -/
theorem original_Hamilton_native_preweighted_finite_kernel (D : ValidPackedDonor)
    (T : PhysicalTarget F) (k : F) (q : MovingInput) (hq : q∈D.region)
    (j : HamiltonCoord) (i : Fin 4) :
    let inputs := actualMovingCorrectionSlots (D.H T k) (D.M T k)
    let xTerms := actualCorrectionExpand (D.nativeMaterialRowExpr j)
    let aTerms := actualCorrectionExpand (D.nativeAxialRowExpr i)
    packedMaterialLinear 0 (D.W T k q) j = nativeCorrectionTermSum inputs xTerms q ∧
      D.ξ T k q i = nativeCorrectionTermSum inputs aTerms q ∧
      (∀ t∈xTerms, t.word.length≤3 ∧ ContDiffOn ℝ ∞ t.coeff D.region) ∧
      (∀ t∈aTerms, t.word.length≤3 ∧ ContDiffOn ℝ ∞ t.coeff D.region) := by
  classical
  intro inputs xTerms aTerms
  let ℓ := ((LinearMap.proj j).comp (packedMaterialLinear 0)).toContinuousLinearMap
  let H := D.H T k
  let M := D.M T k
  have gram : ∀ q∈D.region,(D.L.gram q).det≠0 := fun q hq=>(D.valid.gram hq).self_of_nhds
  have der : ∀ x∈D.region,DifferentiableAt ℝ
      (actualMovingRegisteredOffsetCoordinates D.L.p D.L.X D.L.d D.L.N H) x :=
    fun x hx=>(D.valid.smDecoded (fun q _=>D.Hsmooth T k q) hx).differentiableAt (by simp)
  have E := original_actual_moving_registered_correction_x_expression_exact D.L.p D.L.X D.L.d D.L.N
    H M (fun _=>1) ℓ D.valid.1 gram der hq
  have A := original_actual_moving_registered_correction_axial_expression_exact D.L.p D.L.X D.L.d D.L.N
    H M (fun _=>1) D.valid.1 gram der i hq
  have expE := original_correction_expansion_exact inputs (D.nativeMaterialRowExpr j)
    D.valid.1 (D.actualPreparedSlotsSmooth T k) (D.xCoeff j) hq
  have expA := original_correction_expansion_exact inputs (D.nativeAxialRowExpr i)
    D.valid.1 (D.actualPreparedSlotsSmooth T k) (D.axialCoeff i) hq
  refine ⟨?_,?_,?_,?_⟩
  · apply Eq.trans _ expE
    simp only [W,extendCorrectionByZero,hq,ite_true,nativeMaterialRowExpr]
    simp only [one_smul] at E
    exact E.symm
  · apply Eq.trans _ expA
    simp only [ξ,extendCorrectionByZero,hq,ite_true,nativeAxialRowExpr]
    exact (by simpa only [one_mul,Moving9.Site.shift,Moving9.Site.deficit,Moving9.Site.offset,
      actualMovingRegisteredOffset_is_offsetCoordinates] using A.symm)
  · intro t ht
    exact ⟨(original_correction_expanded_words_bounded _ t ht).trans
      (original_actual_moving_registered_correction_x_expression_order _ _ _ _ _ _),
      original_correction_expanded_coefficients_smooth D.valid.1 _ (D.xCoeff j) t ht⟩
  · intro t ht
    exact ⟨(original_correction_expanded_words_bounded _ t ht).trans
      (original_actual_moving_registered_correction_axial_expression_order _ _ _ _ _ _),
      original_correction_expanded_coefficients_smooth D.valid.1 _ (D.axialCoeff i) t ht⟩

#print axioms original_Hamilton_native_preweighted_finite_kernel
end ValidPackedDonor
end SAQG.Sections.Gravity.Hamilton09

