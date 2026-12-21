import Gravity.Section09ActualNativeCurlException
import Gravity.MaterialOffsetDecode

/-! Supply the actual corrected complement coordinates using the source
native decoder. The true ten prior Gram conditions, rather than
an assumed separate coordinate basis, give its kernel membership. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCurl SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Quantum.MaterialExtrinsic
open Matrix Set Filter
open scoped Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem original_actual_corrected_fourth_normal_decode
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (E : Fin 3→Tangent)
    (hU : AnalyticAt ℝ (movingU p) j.point)
    (body : ∀ i,skewTraceless (E i).2)
    (chart : (offsetDecodedMatrix p j.point).det≠0)
    (orth : ∀ i,lowerGramLeft p j (E i)=0) :
    ∃ e : Fin 3→FieldOffsets,
      (∀ i,offsetTangentLinear p j.point (e i)=E i) ∧
      ∀ i (k : Fin 10),actualCKMap p j N (e i) (Fin.castAdd 3 k)=0 := by
  let e := fun i=>decodedOffsetLift p j.point (E i)
  have Edec i : offsetTangentLinear p j.point (e i)=E i :=
    decoded_offset_lift_surjective p j.point (E i) hU (body i) chart
  refine ⟨e,Edec,?_⟩
  intro i k
  rw [actual_CK_map_entries,Fin.addCases_left]
  change lowerGramLeft p j (offsetTangentLinear p j.point (e i)) k=0
  rw [Edec i,orth i]
  rfl

theorem original_actual_native_fourth_rank_from_corrected_geometry
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (E : Fin 3→Tangent)
    (hU : AnalyticAt ℝ (movingU p) j.point)
    (body : ∀ i,skewTraceless (E i).2)
    (chart : (offsetDecodedMatrix p j.point).det≠0)
    (orth : ∀ i,lowerGramLeft p j (E i)=0)
    (nd : (analyticCKMatrix p j N).det≠0)
    (gram : (Matrix.of (fun i j : Fin 3=>targetPair p.κ (E j) (E i))).det≠0) :
    Function.Injective ((actualNativeComplementNormalProjection p.κ E).comp
      (originalNativeFourthTangent p j N)) := by
  obtain ⟨e,dec,prior⟩ :=
    original_actual_corrected_fourth_normal_decode p j N E hU body chart orth
  exact original_actual_native_fourth_normal_projection_injective p j N E e dec prior nd gram

#print axioms original_actual_corrected_fourth_normal_decode
#print axioms original_actual_native_fourth_rank_from_corrected_geometry
end
end SAQG.Sections.Gravity.MaterialGramConnection
