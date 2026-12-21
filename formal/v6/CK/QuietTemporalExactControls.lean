import CK.QuietTemporalReferenceFit
/-! The precise manuscript E1,E2,E3 columns in the invertible quiet
launch matrix: all ten Gram rows vanish and the true P,Q readings
are the normalized physical choices. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure SAQG.Quantum.MaterialCauchyControl
open SAQG.Quantum.MaterialTwelveRows (SourceRange tangentReads markBasis slipVector phaseVector
  actual_mark_normal_tangent_rows)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietMaterialReference SAQG.Sections.Gravity.QuietAnalyticMeridian
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1000000
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark actualCKMap

def quietTemporalLaunchColumns (ref : Reference) : Fin 3→FieldOffsets :=
  ![actualQuietLiftColumn ref ref.η (.inl (.inr 0)),actualQuietLiftColumn ref ref.η (.inl (.inr 1)),
    actualQuietLiftColumn ref ref.η (.inr 0)]

private def quietTemporalMeasureCol : Fin 3→MeasuredNative13 := ![.inl (.inr 0),.inl (.inr 1),.inr 0]

theorem original_quiet_temporal_control_columns_all_rows
    (ref : Reference) (R : ℝ) (S0 : SourceRange ref) (hR : 0<R)
    (HT : ∀ x∈Ioo (-R) R,0<S ref.S0 x^2-ref.d^2 ∧
      0≤1-(B₁ ref.S0 ref.d x)^2-(f₁ ref.S0 ref.d x)^2)
    (A : let p:=physicalQuietParams ref ref.η
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (materialRingPoint ref.y,0))
    (M : ∀ y,AnalyticAt ℝ (movingActualMark (physicalQuietParams ref ref.η)) (equatorAngularJet y)) :
    let p:=physicalQuietParams ref ref.η
    let E:=quietTemporalLaunchColumns ref
    let N:=actualQuietCompletion ref ref.η
    let read:=actualCKMap p (actualQuietCKJet ref.y) N
    (∀ a (i : Fin 10),read (E a) (Fin.castAdd 3 i)=0) ∧
      (read (E 0) 10=1 ∧ read (E 0) 11=0) ∧
      (read (E 1) 10=0 ∧ read (E 1) 11=1) ∧
      (read (E 2) 10=0 ∧ read (E 2) 11=0) := by
  intro p E N read
  have hc (i : Fin 3) : E i=actualQuietLiftColumn ref ref.η (quietTemporalMeasureCol i) := by fin_cases i <;> rfl
  have hr (i : Fin 3) : tangentReads ref (manuscriptNativeColumn ref (oldNativeColumnsEquiv (quietTemporalMeasureCol i)))=0 := by
    fin_cases i
    · funext k
      exact congrArg (fun L : Matrix (Fin 4) (Fin 2) ℝ=>L k 0) (actual_mark_normal_tangent_rows ref S0)
    · funext k
      exact congrArg (fun L : Matrix (Fin 4) (Fin 2) ℝ=>L k 1) (actual_mark_normal_tangent_rows ref S0)
    · exact (E3_actual_tangent_spatial_null ref S0).1
  have hs (i : Fin 3) : measuredQuietLoweredSpatial p ref.y
      (quietNativeToActual ref.η ref.y ref.θ (manuscriptNativeColumn ref (oldNativeColumnsEquiv (quietTemporalMeasureCol i))))=0 := by
    fin_cases i
    · exact measured_actual_slip_spatial_rows_zero ref R S0 hR (fun x h=>(HT x h).1) A
    · exact measured_actual_phase_spatial_rows_zero ref R S0 hR HT A
    · exact measured_actual_compensated_third_spatial_rows_zero ref R S0 hR HT A
  refine ⟨?_,?_⟩
  · intro a i
    rw [hc]
    induction i using Fin.addCases (m:=4) (n:=6) with
    | left i =>
      have T:=actual_quiet_ck_tangent_map_on_decoded_column ref ref.η R S0 hR (fun x h=>(HT x h).1)
        A N (oldNativeColumnsEquiv (quietTemporalMeasureCol a)) i
      change read (actualQuietLiftColumn ref ref.η (quietTemporalMeasureCol a)) (Fin.castAdd 3 (Fin.castAdd 6 i))=
        tangentReads ref (manuscriptNativeColumn ref (oldNativeColumnsEquiv (quietTemporalMeasureCol a))) i at T
      rw [hr] at T
      exact T
    | right i =>
      let l:=measuredToActualCKSpatial.symm i
      have T:=actual_quiet_ck_spatial_map_on_decoded_column ref ref.η S0 A N
        (oldNativeColumnsEquiv (quietTemporalMeasureCol a)) l
      change read (actualQuietLiftColumn ref ref.η (quietTemporalMeasureCol a))
        (Fin.castAdd 3 (Fin.natAdd 4 (measuredToActualCKSpatial l)))=
        -measuredQuietLoweredSpatial p ref.y
          (quietNativeToActual ref.η ref.y ref.θ (manuscriptNativeColumn ref (oldNativeColumnsEquiv (quietTemporalMeasureCol a)))) l at T
      have e : measuredToActualCKSpatial l=i:=measuredToActualCKSpatial.apply_symm_apply _
      rw [e,hs] at T
      simpa only [Pi.zero_apply,neg_zero] using T
  · obtain ⟨P0,P1,P2⟩:=literal_quiet_CK_normalized_mark_controls ref ref.η S0 A M
    exact ⟨⟨congrArg Prod.fst P0,congrArg Prod.snd P0⟩,
      ⟨congrArg Prod.fst P1,congrArg Prod.snd P1⟩,⟨congrArg Prod.fst P2,congrArg Prod.snd P2⟩⟩

#print axioms original_quiet_temporal_control_columns_all_rows
end
end SAQG.Sections.Gravity.MaterialExterior
