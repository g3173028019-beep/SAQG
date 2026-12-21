import Gravity.MaterialActualCKQuietRows
import Quantum.MaterialCauchyPivot

/-! Direct closure criterion for the actual quiet temporal matrix:
the native block equality is produced by the measured row proofs,
not supplied as an invertibility premise. -/
open Matrix
open scoped Matrix
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Quantum.MaterialCauchyControl
open SAQG.Sections.Gravity.QuietAnalyticChart
noncomputable section
set_option maxHeartbeats 1300000

abbrev MeasuredNative13 := Twelve ⊕ Fin 1

def oldNativeColumnsEquiv : MeasuredNative13 ≃ NativeColumns where
  toFun j := match j with
    | .inl (.inl i) => .inl i
    | .inl (.inr i) => .inr (.inl i)
    | .inr i => .inr (.inr i)
  invFun j := match j with
    | .inl i => .inl (.inl i)
    | .inr (.inl i) => .inl (.inr i)
    | .inr (.inr i) => .inr i
  left_inv j := by rcases j with (j|j)|j <;> rfl
  right_inv j := by rcases j with j|(j|j) <;> rfl

def measuredNativeCKIndex : MeasuredNative13 ≃ Fin 13 :=
  oldNativeColumnsEquiv.trans
    ((Equiv.sumCongr
      ((Equiv.sumCongr (Equiv.refl (Fin 4)) measuredToActualCKSpatial).trans
        (finSumFinEquiv : Fin 4 ⊕ Fin 6 ≃ Fin 10))
      (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3)).trans
      (finSumFinEquiv : Fin 10 ⊕ Fin 3 ≃ Fin 13))

def actualQuietCompletion (p : Reference) (η : ℝ) : Tangent :=
  quietNativeToActual η p.y p.θ (E3 p)

def actualQuietLiftColumn (p : Reference) (η : ℝ) (j : MeasuredNative13) : FieldOffsets :=
  decodedOffsetLift (physicalQuietParams p η) (materialRingPoint p.y,0)
    (quietNativeToActual η p.y p.θ (manuscriptNativeColumn p (oldNativeColumnsEquiv j)))

def actualQuietLiftTable (p : Reference) (η : ℝ) : Matrix (Fin 13) (Fin 13) ℝ :=
  Matrix.of fun i j => actualQuietLiftColumn p η (measuredNativeCKIndex.symm j) i

def quietNativeRowSign (i : MeasuredNative13) : ℝ := match i with
  | .inl (.inl (.inr _)) => -1
  | _ => 1

private theorem quietNativeRowSign_ne_zero (i : MeasuredNative13) : quietNativeRowSign i≠0 := by
  rcases i with ((i|i)|i)|i <;> norm_num [quietNativeRowSign]

def actualQuietSignedReadout (p : Reference) (η : ℝ) : Matrix MeasuredNative13 MeasuredNative13 ℝ :=
  Matrix.of fun i j => quietNativeRowSign i*
    actualCKMap (physicalQuietParams p η) (actualQuietCKJet p.y) (actualQuietCompletion p η)
      (actualQuietLiftColumn p η j) (measuredNativeCKIndex i)

private theorem indexed_signed_matrix_entries
    (e : MeasuredNative13 ≃ Fin 13) (sgn : MeasuredNative13→ℝ)
    (A : Matrix (Fin 13) (Fin 13) ℝ) (v : MeasuredNative13→Fin 13→ℝ) :
    (Matrix.of fun i j => sgn i*((A *ᵥ v j) (e i)))=
      diagonal sgn *
        (A*(Matrix.of fun i j => v (e.symm j) i)).submatrix e e := by
  ext i j
  rw [Matrix.of_apply,Matrix.diagonal_mul,Matrix.submatrix_apply]
  simp only [Matrix.of_apply,Matrix.mul_apply,Matrix.mulVec,dotProduct,Equiv.symm_apply_apply]

attribute [local irreducible] analyticCKMatrix actualCKMap actualQuietLiftColumn actualQuietCompletion
attribute [local irreducible] actualQuietCKJet physicalQuietParams measuredNativeCKIndex

/-- The exact measured map is a signed, simultaneously reindexed
product of the original Cauchy matrix and the actual decoded lifts. -/
theorem quiet_signed_readout_eq_scaled_product (p : Reference) (η : ℝ) :
    actualQuietSignedReadout p η=
      diagonal quietNativeRowSign *
        (analyticCKMatrix (physicalQuietParams p η) (actualQuietCKJet p.y) (actualQuietCompletion p η) *
          actualQuietLiftTable p η).submatrix measuredNativeCKIndex measuredNativeCKIndex := by
  let A := analyticCKMatrix (physicalQuietParams p η) (actualQuietCKJet p.y) (actualQuietCompletion p η)
  let M := actualCKMap (physicalQuietParams p η) (actualQuietCKJet p.y) (actualQuietCompletion p η)
  have E (u : Fin 13→ℝ) : A *ᵥ u=M u := by
    unfold A M
    rw [←actual_CK_matrix_represents_readout,LinearMap.toMatrix'_mulVec]
  let v := actualQuietLiftColumn p η
  have H := indexed_signed_matrix_entries measuredNativeCKIndex quietNativeRowSign A v
  change actualQuietSignedReadout p η =
    diagonal quietNativeRowSign *
      (A*(Matrix.of fun i j => v (measuredNativeCKIndex.symm j) i)).submatrix
        measuredNativeCKIndex measuredNativeCKIndex
  rw [←H]
  unfold actualQuietSignedReadout
  change (Matrix.of fun i j => quietNativeRowSign i * (M (v j)) (measuredNativeCKIndex i))=_
  simp only [E]

/-- Once each physical measured row has been matched to the named
native block, the genuine temporal system has rank 13. The supplied
equality is a row identity, not a determinant or invertibility premise. -/
theorem actual_quiet_nonsingular_from_measured_native_block
    (p : Reference) (η : ℝ) (hp : SourceRange p)
    (S : Matrix (Fin 6) (Fin 4) ℝ) (N : Matrix (Fin 2) (Fin 4⊕Fin 6) ℝ)
    (G : Matrix (Fin 1) Twelve ℝ)
    (hRows : actualQuietSignedReadout p η=thirteenReferenceMap p S N G) :
    (analyticCKMatrix (physicalQuietParams p η) (actualQuietCKJet p.y) (actualQuietCompletion p η)).det≠0 := by
  have h := sealed_actual_thirteen_map_invertible p hp S N G
  rw [←hRows,quiet_signed_readout_eq_scaled_product,Matrix.det_mul,
    Matrix.det_submatrix_equiv_self,Matrix.det_mul] at h
  exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2).1

#print axioms quiet_signed_readout_eq_scaled_product
#print axioms actual_quiet_nonsingular_from_measured_native_block
end
end SAQG.Sections.Gravity.MaterialGramConnection

