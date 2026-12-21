import CK.ActualTemporalGramCarry
/-! The five/eight actual early solved rows use the literal history's
intrinsic Gram acceleration. Inactive reference completion slots are
not substituted for either earlier transverse derivative. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder
open Filter Set Matrix
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 1024

private theorem actual_history_field_symm (p : ChartParameters) {X : TX StageSpace→MovingInput} {q : TX StageSpace}
    (H : AnalyticAt ℝ X q) (A : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X q))
    (u v : TX StageSpace) :
    secondForm (movingLaboratory p ∘ X) (movingU p ∘ X) (movingInv p ∘ X) u v q=
    secondForm (movingLaboratory p ∘ X) (movingU p ∘ X) (movingInv p ∘ X) v u q :=
  let P:=analytic_material_field_pulled_back H A
  raised_connection_torsion_free P.lab P.compact P.inverse P.inverseOn u v

private theorem actual_mixed_target_second_swap (p : ChartParameters) {X : TX StageSpace→MovingInput} {q : TX StageSpace}
    (H : AnalyticAt ℝ X q) (A : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X q))
    (u v : TX StageSpace) :
    secondForm (movingLaboratory p ∘ X) (movingU p ∘ X) (movingInv p ∘ X) u v q=
      actualChartLowerSecond p (X q) (readPartial X u q) (readPartial X v q)
        (readPartial (readPartial X u) v q) := by
  rw [actual_history_field_symm p H A u v,actual_native_history_second_form p v u H A]
  unfold actualChartLowerSecond
  rw [raised_connection_torsion_free A.lab A.compact A.inverse A.inverseOn (readPartial X v q) (readPartial X u q)]

def physicalGramSpatialForcing {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (κ : ℝ) (G : TX P→Laboratory) (U C : TX P→M3)
    (d : Fin 3→TX P) (pData : SpatialStageForcing) (q : TX P) (i k : Fin 3) : ℝ :=
  let X:=targetVelocity G U C
  let B:=secondForm G U C
  pData.da i k+pData.da k i-pData.dss_g i k+
    2*targetPair κ (B eₜ (d i) q) (B eₜ (d k) q)+
    2*targetPair κ (targetCurvature (X eₜ q) (X (d i) q) (X eₜ q)) (X (d k) q)

theorem original_actual_z_CK_transports_physical_gram_rows
    (p : ChartParameters) (r : TX StageSpace→LowerCKJet) (g : TX StageSpace→SpatialStageForcing)
    (N : TX StageSpace→Tangent) (c : TX StageSpace→Fin 8→ℝ)
    (X : TX StageSpace→MovingInput) (q : TX StageSpace) (y : StageSpace)
    (H : AnalyticAt ℝ X q)
    (A : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X q))
    (D : (offsetDecodedMatrix p (X q)).det≠0)
    (Ndet : (analyticCKMatrix p (packZCauchyKnown (r q) (earlyZActualLower y X q)) (N q)).det≠0)
    (P : CKSecondOrderAt (fun _ : Unit=>y) (originalZStageFirstRhs p r g N c) X q) :
    let G:=movingLaboratory p ∘ X
    let U:=movingU p ∘ X
    let C:=movingInv p ∘ X
    let d : Fin 3→TX StageSpace:=![eₜ,0,transverseAxis y]
    let V:=targetVelocity G U C
    let B:=secondForm G U C
    targetPair p.κ (B eₜ eₜ q) (V eₜ q)=(g q).ds_gss/2 ∧
    targetPair p.κ (B eₜ eₜ q) (V (d 2) q)=(g q).a 2 ∧
    2*targetPair p.κ (B eₜ eₜ q) (B (d 2) (d 2) q)=physicalGramSpatialForcing p.κ G U C
      d (g q) q 2 2 := by
  intro G U C d V B
  let j:=packZCauchyKnown (r q) (earlyZActualLower y X q)
  let a:=zStageCovariantCoordinates p j (g q) (N q) (c q)
  let W:=actualChartVelocity p j.point (offsetDirection a)
  have e : readPartial (readPartial X evolutionAxis) evolutionAxis q=spatialStageOrdinaryAcceleration p j 0 a:=P
  have bss := actual_native_history_second_form p eₜ eₜ H A
  change B eₜ eₜ q=actualChartLowerSecond p j.point (j.spatialRate 0) (j.spatialRate 0)
    (readPartial (readPartial X evolutionAxis) evolutionAxis q) at bss
  rw [e] at bss
  have L : B eₜ eₜ q=W:=bss.trans (original_spatial_stage_ordinary_correction p j 0 a A D)
  have Vs : V eₜ q=actualChartVelocity p j.point (j.spatialRate 0):=
    target_velocity_of_actual_history_pullback eₜ H A
  have Vy : V (d 2) q=actualChartVelocity p j.point (j.spatialRate 2):=
    target_velocity_of_actual_history_pullback (d 2) H A
  have By : B (d 2) (d 2) q=actualLowerSpatial p j 2 2 :=
    actual_native_history_second_form p (d 2) (d 2) H A
  have Bsy : B eₜ (d 2) q=actualLowerSpatial p j 0 2 :=
    actual_mixed_target_second_swap p H A eₜ (d 2)
  have R0 := original_z_early_stage_prescribed_acceleration_rows p j (g q) (N q) (c q) Ndet 0
  have R1 := original_z_early_stage_prescribed_acceleration_rows p j (g q) (N q) (c q) Ndet 1
  have R2 := original_z_early_stage_prescribed_acceleration_rows p j (g q) (N q) (c q) Ndet 2
  change targetPair p.κ W (actualChartVelocity p j.point (j.spatialRate 0))=(g q).ds_gss/2 at R0
  change targetPair p.κ W (actualChartVelocity p j.point (j.spatialRate 2))=(g q).a 2 at R1
  change 2*targetPair p.κ W (actualLowerSpatial p j 2 2)=spatialStageGramForcing p j (g q) 0 2 2 at R2
  rw [←L,←Vs] at R0
  rw [←L,←Vy] at R1
  rw [←L,←By] at R2
  unfold spatialStageGramForcing at R2
  rw [←Vs,←Vy,←Bsy] at R2
  exact ⟨R0,R1,R2⟩

theorem original_actual_x_CK_transports_physical_gram_rows
    (p : ChartParameters) (r : TX StageSpace→LowerCKJet) (g : TX StageSpace→SpatialStageForcing)
    (N : TX StageSpace→Tangent) (c : TX StageSpace→Fin 5→ℝ)
    (X : TX StageSpace→MovingInput) (q : TX StageSpace) (z y : StageSpace)
    (H : AnalyticAt ℝ X q)
    (A : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X q))
    (D : (offsetDecodedMatrix p (X q)).det≠0)
    (Ndet : (analyticCKMatrix p (packXCauchyKnown (r q) (earlyXActualLower z y X q)) (N q)).det≠0)
    (P : CKSecondOrderAt ![z,y] (originalXStageFirstRhs p r g N c) X q) :
    let G:=movingLaboratory p ∘ X
    let U:=movingU p ∘ X
    let C:=movingInv p ∘ X
    let d : Fin 3→TX StageSpace:=![transverseAxis z,eₜ,transverseAxis y]
    let V:=targetVelocity G U C
    let B:=secondForm G U C
    targetPair p.κ (B eₜ eₜ q) (V eₜ q)=(g q).ds_gss/2 ∧
    (∀ i : Fin 3,i≠1→targetPair p.κ (B eₜ eₜ q) (V (d i) q)=(g q).a i) ∧
    (∀ i k : Fin 3,(i=0 ∧ k=0)∨(i=0 ∧ k=2)∨(i=2 ∧ k=2)→
      2*targetPair p.κ (B eₜ eₜ q) (B (d i) (d k) q)=physicalGramSpatialForcing p.κ G U C
        d (g q) q i k) := by
  intro G U C d V B
  let j:=packXCauchyKnown (r q) (earlyXActualLower z y X q)
  let a:=xStageCovariantCoordinates p j (g q) (N q) (c q)
  let W:=actualChartVelocity p j.point (offsetDirection a)
  have e : readPartial (readPartial X evolutionAxis) evolutionAxis q=spatialStageOrdinaryAcceleration p j 1 a:=P
  have bss := actual_native_history_second_form p eₜ eₜ H A
  change B eₜ eₜ q=actualChartLowerSecond p j.point (j.spatialRate 1) (j.spatialRate 1)
    (readPartial (readPartial X evolutionAxis) evolutionAxis q) at bss
  rw [e] at bss
  have L : B eₜ eₜ q=W:=bss.trans (original_spatial_stage_ordinary_correction p j 1 a A D)
  have Vd (i : Fin 3) : V (d i) q=actualChartVelocity p j.point (j.spatialRate i):=
    by fin_cases i <;> exact target_velocity_of_actual_history_pullback _ H A
  have Bsi (i : Fin 3) (h : i≠1) : B eₜ (d i) q=actualLowerSpatial p j 1 i :=
    by fin_cases i
       · exact actual_mixed_target_second_swap p H A eₜ (d 0)
       · exact (h rfl).elim
       · exact actual_mixed_target_second_swap p H A eₜ (d 2)
  have Bij00 : B (d 0) (d 0) q=actualLowerSpatial p j 0 0 := actual_native_history_second_form p (d 0) (d 0) H A
  have Bij02 : B (d 0) (d 2) q=actualLowerSpatial p j 0 2 := actual_native_history_second_form p (d 0) (d 2) H A
  have Bij22 : B (d 2) (d 2) q=actualLowerSpatial p j 2 2 := actual_native_history_second_form p (d 2) (d 2) H A
  have R (i : Fin 8) := original_x_early_stage_prescribed_acceleration_rows p j (g q) (N q) (c q) Ndet i
  have C0 : targetPair p.κ W (actualChartVelocity p j.point (j.spatialRate 1))=(g q).ds_gss/2 := R 0
  have Cm (i : Fin 3) (H : i≠1) :
      targetPair p.κ W (actualChartVelocity p j.point (j.spatialRate i))=(g q).a i := by
    fin_cases i
    · exact R 1
    · exact (H rfl).elim
    · exact R 2
  have Cs (i k : Fin 3) (E : (i=0 ∧ k=0)∨(i=0 ∧ k=2)∨(i=2 ∧ k=2)) :
      2*targetPair p.κ W (actualLowerSpatial p j i k)=spatialStageGramForcing p j (g q) 1 i k := by
    rcases E with E|E|E
    · rcases E with ⟨rfl,rfl⟩;exact R 3
    · rcases E with ⟨rfl,rfl⟩;exact R 4
    · rcases E with ⟨rfl,rfl⟩;exact R 5
  refine ⟨?_,?_,?_⟩
  · rw [L,show V eₜ q=V (d 1) q from rfl,Vd];exact C0
  · intro i Hi;rw [L,Vd];exact Cm i Hi
  · intro i k E
    have J := Cs i k E
    have Hi : i≠1 := by rcases E with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
    have Hk : k≠1 := by rcases E with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
    rw [←L] at J
    unfold spatialStageGramForcing at J
    rw [←Vd,←Vd,←Vd,←Bsi i Hi,←Bsi k Hk] at J
    rcases E with E|E|E
    · rcases E with ⟨rfl,rfl⟩;rw [Bij00];exact J
    · rcases E with ⟨rfl,rfl⟩;rw [Bij02];exact J
    · rcases E with ⟨rfl,rfl⟩;rw [Bij22];exact J

#print axioms original_actual_z_CK_transports_physical_gram_rows
#print axioms original_actual_x_CK_transports_physical_gram_rows
end
end SAQG.Sections.Gravity.MaterialExterior
