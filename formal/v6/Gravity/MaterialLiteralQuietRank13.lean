import Gravity.MaterialQuietCKRegisteredControls
import Gravity.MaterialMeasuredThirdColumn
import Gravity.MaterialMeasuredSlipNull
import Gravity.MaterialMeasuredSixSpatialRank

/-! Exact thirteen-row rank of the original temporal Cauchy operator at
the quiet reference ring. Free lower blocks take their literal measured
entries; the decisive block identities come from the actual field
derivatives and actual register covectors, not a rank hypothesis. -/
open Set Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialTwelveRows
open SAQG.Quantum.MaterialCauchyControl
open SAQG.Quantum.MaterialExtrinsic (testC testZ transported)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 1024

private theorem measured_tangent_ck_index (i : Fin 4) :
    measuredNativeCKIndex (.inl (.inl (.inl i)))=Fin.castAdd 3 (Fin.castAdd 6 i) := by
  fin_cases i <;> rfl

private theorem measured_spatial_ck_index (i : Fin 6) :
    measuredNativeCKIndex (.inl (.inl (.inr i)))=
      Fin.castAdd 3 (Fin.natAdd 4 (measuredToActualCKSpatial i)) := by
  fin_cases i <;> rfl

private theorem measured_mark_ck_index_zero :
    measuredNativeCKIndex (.inl (.inr 0))=(10:Fin 13) := rfl
private theorem measured_mark_ck_index_one :
    measuredNativeCKIndex (.inl (.inr 1))=(11:Fin 13) := rfl

private theorem measured_native_tangent_entry
    (p : Reference) (R : ℝ) (hp : SourceRange p) (hR : 0<R)
    (hT : ∀ x∈Ioo (-R) R, 0<S p.S0 x^2-p.d^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p p.η))
      (movingU (physicalQuietParams p p.η)) (movingInv (physicalQuietParams p p.η))
      (materialRingPoint p.y,0))
    (i : Fin 4) (j : MeasuredNative13) :
    actualQuietSignedReadout p p.η (.inl (.inl (.inl i))) j=
      tangentReads p (manuscriptNativeColumn p (oldNativeColumnsEquiv j)) i := by
  have hs : quietNativeRowSign (.inl (.inl (.inl i)))=1 := rfl
  rw [actualQuietSignedReadout,Matrix.of_apply,hs,one_mul,measured_tangent_ck_index]
  exact actual_quiet_ck_tangent_map_on_decoded_column p p.η R hp hR hT hF
    (actualQuietCompletion p p.η) (oldNativeColumnsEquiv j) i

private theorem measured_native_spatial_entry (p : Reference) (hp : SourceRange p)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p p.η))
      (movingU (physicalQuietParams p p.η)) (movingInv (physicalQuietParams p p.η))
      (materialRingPoint p.y,0))
    (i : Fin 6) (j : MeasuredNative13) :
    actualQuietSignedReadout p p.η (.inl (.inl (.inr i))) j=
      measuredQuietLoweredSpatial (physicalQuietParams p p.η) p.y
        (quietNativeToActual p.η p.y p.θ (manuscriptNativeColumn p (oldNativeColumnsEquiv j))) i := by
  have h := actual_quiet_ck_spatial_map_on_decoded_column p p.η hp hF
    (actualQuietCompletion p p.η) (oldNativeColumnsEquiv j) i
  dsimp only at h
  rw [actualQuietSignedReadout,Matrix.of_apply,quietNativeRowSign,measured_spatial_ck_index]
  change (-1:ℝ)*actualCKMap _ _ _ (decodedOffsetLift _ _ _) _=_
  rw [h,neg_one_mul,neg_neg]

theorem actual_literal_quiet_thirteen_rows_nonsingular
    (p : Reference) (R : ℝ) (hp : SourceRange p) (hR : 0<R)
    (hT : ∀ x∈Ioo (-R) R, 0<S p.S0 x^2-p.d^2 ∧ 0<1-(B₁ p.S0 p.d x)^2-(f₁ p.S0 p.d x)^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p p.η))
      (movingU (physicalQuietParams p p.η)) (movingInv (physicalQuietParams p p.η))
      (materialRingPoint p.y,0))
    (hM : ∀ y, AnalyticAt ℝ (movingActualMark (physicalQuietParams p p.η)) (equatorAngularJet y)) :
    (analyticCKMatrix (physicalQuietParams p p.η) (actualQuietCKJet p.y)
      (actualQuietCompletion p p.η)).det≠0 := by
  let M := actualQuietSignedReadout p p.η
  let Qs : Matrix (Fin 6) (Fin 4) ℝ := Matrix.of fun i j => M (.inl (.inl (.inr i))) (.inl (.inl (.inl j)))
  let Rs : Matrix (Fin 2) (Fin 4⊕Fin 6) ℝ := Matrix.of fun i j => M (.inl (.inr i)) (.inl (.inl j))
  let Cs : Matrix (Fin 1) Twelve ℝ := Matrix.of fun i j => M (.inr i) (.inl j)
  have hT' : ∀ x∈Ioo (-R) R, 0<S p.S0 x^2-p.d^2 ∧
      0≤1-(B₁ p.S0 p.d x)^2-(f₁ p.S0 p.d x)^2 :=
    fun x hx => ⟨(hT x hx).1,(hT x hx).2.le⟩
  have hL := measured_actual_slip_spatial_rows_zero p R hp hR (fun x hx => (hT x hx).1) hF
  have hP := measured_actual_phase_spatial_rows_zero p R hp hR hT' hF
  have h3 := measured_actual_compensated_third_spatial_rows_zero p R hp hR hT' hF
  obtain ⟨hE1,hE2,hE3⟩ := literal_quiet_CK_normalized_mark_controls p p.η hp hF hM
  have hNativeE3T := (E3_actual_tangent_spatial_null p hp).1
  have hNativeE3 := E3_verified_column_zero p hp
  have hMark : markBlock p=1 := actual_independent_mark_readings p hp
  apply actual_quiet_nonsingular_from_measured_native_block p p.η hp Qs Rs Cs
  ext i j
  rcases i with ((i|i)|i)|i <;> rcases j with ((j|j)|j)|j
  · exact measured_native_tangent_entry p R hp hR (fun x hx => (hT x hx).1) hF i _
  · exact measured_native_tangent_entry p R hp hR (fun x hx => (hT x hx).1) hF i _
  · exact measured_native_tangent_entry p R hp hR (fun x hx => (hT x hx).1) hF i _
  · exact measured_native_tangent_entry p R hp hR (fun x hx => (hT x hx).1) hF i _
  · rfl
  · exact (measured_native_spatial_entry p hp hF i _).trans
      (measured_native_six_spatial_block p R hp hR hT hF i j)
  · have h := measured_native_spatial_entry p hp hF i (.inl (.inr j))
    rw [h]
    fin_cases j
    · change _ = markSpatialColumns p 0 i
      rw [actual_mark_spatial_columns_zero p hp]
      exact congrFun hL i
    · change _ = markSpatialColumns p 1 i
      rw [actual_mark_spatial_columns_zero p hp]
      exact congrFun hP i
  · have h := measured_native_spatial_entry p hp hF i (.inr j)
    rw [h]
    change _ = E3VerifiedColumn p (.inl (.inr i))
    rw [hNativeE3]
    exact congrFun h3 i
  · rfl
  · rfl
  · have h0 := congrArg Prod.fst hE1
    have h1 := congrArg Prod.snd hE1
    have h2 := congrArg Prod.fst hE2
    have h3 := congrArg Prod.snd hE2
    change actualQuietSignedReadout p p.η (.inl (.inr i)) (.inl (.inr j)) = markBlock p i j
    rw [hMark]
    fin_cases i <;> fin_cases j
    · simpa [actualQuietSignedReadout,quietNativeRowSign,measured_mark_ck_index_zero] using h0
    · simpa [actualQuietSignedReadout,quietNativeRowSign,measured_mark_ck_index_zero] using h2
    · simpa [actualQuietSignedReadout,quietNativeRowSign,measured_mark_ck_index_one] using h1
    · simpa [actualQuietSignedReadout,quietNativeRowSign,measured_mark_ck_index_one] using h3
  · have h0 := congrArg Prod.fst hE3
    have h1 := congrArg Prod.snd hE3
    change actualQuietSignedReadout p p.η (.inl (.inr i)) (.inr j) = E3VerifiedColumn p (.inr i)
    rw [hNativeE3]
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    fin_cases i
    · simpa [actualQuietSignedReadout,quietNativeRowSign,measured_mark_ck_index_zero] using h0
    · simpa [actualQuietSignedReadout,quietNativeRowSign,measured_mark_ck_index_one] using h1
  · rfl
  · rfl
  · rfl
  · have hi : i=0 := Subsingleton.elim _ _
    have hj : j=0 := Subsingleton.elim _ _
    subst i
    subst j
    have ht : measuredNativeCKIndex (.inr 0)=(12:Fin 13) := rfl
    have hs : quietNativeRowSign (.inr 0)=1 := rfl
    have hD := manuscript_native_column_lifts p p.η hp hF (.inr (.inr 0))
    dsimp only at hD
    rw [actualQuietSignedReadout,Matrix.of_apply,hs,one_mul,ht,actual_CK_map_entries]
    change targetPair p.κ
      (offsetTangentLinear (physicalQuietParams p p.η) (materialRingPoint p.y,0)
        (decodedOffsetLift (physicalQuietParams p p.η) (materialRingPoint p.y,0)
          (quietNativeToActual p.η p.y p.θ (manuscriptNativeColumn p (.inr (.inr 0))))))
      (quietNativeToActual p.η p.y p.θ (E3 p))=
        SAQG.Quantum.MaterialTwelveRows.targetPair p.κ (E3 p) (E3 p)
    rw [hD]
    exact quiet_native_to_actual_isometry _ _ _ _ _ _

#print axioms actual_literal_quiet_thirteen_rows_nonsingular
end
end SAQG.Sections.Gravity.MaterialGramConnection
