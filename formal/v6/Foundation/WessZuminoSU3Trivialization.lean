import Foundation.WessZuminoSU3Pivot

/-! Actual patchwise inverse last-column trivialization, recovered
only from the explicit section and the previously proved exact
stabilizer. Both coordinate formulas are ambient-smooth on their
respective patches. No fibration exact-sequence axiom is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino ComplexConjugate
namespace SAQG.Foundation.WessZumino

abbrev SU3PivotTotal := {U : Mat3 //
  U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧ su3LastColumn U ∈ su3PivotOpen}
abbrev SU3PivotBase := {v : SU3Column // IsSU3UnitColumn v ∧ v ∈ su3PivotOpen}
abbrev SU2BlockCoords := {p : ℂ × ℂ // ‖p.1‖^2+‖p.2‖^2=1}

noncomputable def su3PivotResidual (U : Mat3) : Mat3 :=
  star (su3PivotSection (su3LastColumn U)) * U

noncomputable def su3PivotCoordinates (U : Mat3) : SU3Column × (ℂ × ℂ) :=
  (su3LastColumn U, (su3PivotResidual U 0 0,su3PivotResidual U 0 1))

noncomputable def su3PivotRebuild (x : SU3Column × (ℂ × ℂ)) : Mat3 :=
  su3PivotSection x.1 * embeddedSU2Block x.2.1 x.2.2

theorem su3PivotResidual_exact (U : SU3PivotTotal) :
    ‖su3PivotResidual U.1 0 0‖^2+‖su3PivotResidual U.1 0 1‖^2=1 ∧
      su3PivotResidual U.1 = embeddedSU2Block (su3PivotResidual U.1 0 0)
        (su3PivotResidual U.1 0 1) := by
  let v := su3LastColumn U.1
  let S := su3PivotSection v
  have hv := U.2.2
  have hS := su3PivotSection_specialUnitary v hv (su3LastColumn_unit U.1 U.2.1)
  have hL := su3PivotSection_lastColumn v hv
  have hW : su3PivotResidual U.1 ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
    let s : Matrix.specialUnitaryGroup (Fin 3) ℂ := ⟨S,hS⟩
    exact mul_mem (star s).property U.2.1
  have hN : su3LastColumn (su3PivotResidual U.1) = su3North := by
    have hSt := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hS).1
    change su3LastColumn (star S * U.1) = su3North
    rw [su3LastColumn_mul,show su3LastColumn U.1 = su3LastColumn S from hL.symm,
      ← su3LastColumn_mul,hSt,su3LastColumn_one]
  obtain ⟨z,w,hzw,he⟩ := (su3LastColumn_stabilizer_exact _ hW).mp hN
  rw [he]
  exact ⟨hzw,rfl⟩

noncomputable def su3PivotDecode (U : SU3PivotTotal) : SU3PivotBase × SU2BlockCoords :=
  (⟨(su3PivotCoordinates U.1).1,su3LastColumn_unit U.1 U.2.1,U.2.2⟩,
    ⟨(su3PivotCoordinates U.1).2,(su3PivotResidual_exact U).1⟩)

theorem su3PivotRebuild_lastColumn (p : SU3PivotBase × SU2BlockCoords) :
    su3LastColumn (su3PivotRebuild (p.1.1,p.2.1)) = p.1.1 := by
  rw [su3PivotRebuild,su3LastColumn_mul,embeddedSU2_lastColumn,su3MulVec_north,
    su3PivotSection_lastColumn _ p.1.2.2]

noncomputable def su3PivotEncode (p : SU3PivotBase × SU2BlockCoords) : SU3PivotTotal :=
  ⟨su3PivotRebuild (p.1.1,p.2.1),
    mul_mem (su3PivotSection_specialUnitary p.1.1 p.1.2.2 p.1.2.1)
      (embeddedUnitSU2_specialUnitary _ _ p.2.2),
    (su3PivotRebuild_lastColumn p).symm ▸ p.1.2.2⟩

theorem su3Pivot_residual_of_rebuild (p : SU3PivotBase × SU2BlockCoords) :
    su3PivotResidual (su3PivotRebuild (p.1.1,p.2.1)) =
      embeddedSU2Block p.2.1.1 p.2.1.2 := by
  have hS := su3PivotSection_specialUnitary p.1.1 p.1.2.2 p.1.2.1
  have hSt := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hS).1
  rw [su3PivotResidual,su3PivotRebuild_lastColumn,su3PivotRebuild,← mul_assoc,hSt,one_mul]

noncomputable def su3PivotTrivialization : SU3PivotTotal ≃ SU3PivotBase × SU2BlockCoords where
  toFun := su3PivotDecode
  invFun := su3PivotEncode
  left_inv U := by
    apply Subtype.ext
    change su3PivotSection (su3LastColumn U.1) *
      embeddedSU2Block (su3PivotResidual U.1 0 0) (su3PivotResidual U.1 0 1) = U.1
    rw [← (su3PivotResidual_exact U).2,su3PivotResidual,← mul_assoc]
    have hS := su3PivotSection_specialUnitary (su3LastColumn U.1) U.2.2 (su3LastColumn_unit U.1 U.2.1)
    rw [Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hS).1,one_mul]
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      exact su3PivotRebuild_lastColumn p
    · apply Subtype.ext
      change (su3PivotResidual (su3PivotRebuild (p.1.1,p.2.1)) 0 0,
        su3PivotResidual (su3PivotRebuild (p.1.1,p.2.1)) 0 1) = p.2.1
      rw [su3Pivot_residual_of_rebuild]
      rfl

noncomputable def su3LastColumnCLM : Mat3 →L[ℝ] SU3Column :=
  (show Mat3 →ₗ[ℝ] SU3Column from
    { toFun := su3LastColumn
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }).toContinuousLinearMap

noncomputable def su3EntryCLM (i j : Fin 3) : Mat3 →L[ℝ] ℂ :=
  (show Mat3 →ₗ[ℝ] ℂ from
    { toFun := fun M => M i j
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }).toContinuousLinearMap

theorem su3PivotCoordinates_contDiffOn (n : WithTop ℕ∞) :
    ContDiffOn ℝ n su3PivotCoordinates (su3LastColumn ⁻¹' su3PivotOpen) := by
  have hV : ContDiff ℝ n su3LastColumn := su3LastColumnCLM.contDiff
  have hS : ContDiffOn ℝ n (fun U => su3PivotSection (su3LastColumn U)) (su3LastColumn ⁻¹' su3PivotOpen) :=
    (su3PivotSection_contDiffOn n).comp hV.contDiffOn (fun _ h => h)
  have hR : ContDiffOn ℝ n su3PivotResidual (su3LastColumn ⁻¹' su3PivotOpen) :=
    (daggerCLM.contDiff.comp_contDiffOn hS).mul contDiffOn_id
  have hZ : ContDiffOn ℝ n (fun U => su3PivotResidual U 0 0) (su3LastColumn ⁻¹' su3PivotOpen) :=
    (su3EntryCLM 0 0).contDiff.comp_contDiffOn hR
  have hW : ContDiffOn ℝ n (fun U => su3PivotResidual U 0 1) (su3LastColumn ⁻¹' su3PivotOpen) :=
    (su3EntryCLM 0 1).contDiff.comp_contDiffOn hR
  exact hV.contDiffOn.prodMk (hZ.prodMk hW)

theorem embeddedSU2Block_contDiff (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun p : ℂ × ℂ => embeddedSU2Block p.1 p.2) := by
  have hZ : ContDiff ℝ n (fun p : ℂ × ℂ => p.1) := contDiff_fst
  have hW : ContDiff ℝ n (fun p : ℂ × ℂ => p.2) := contDiff_snd
  have h : ContDiff ℝ n (fun p : ℂ × ℂ =>
      (fun i j => embeddedSU2Block p.1 p.2 i j : Fin 3 → Fin 3 → ℂ)) := by
    apply contDiff_pi.2
    intro i
    apply contDiff_pi.2
    intro j
    fin_cases i <;> fin_cases j <;>
      first | exact hZ | exact hW | exact contDiff_const |
        exact (Complex.conjCLE.contDiff.comp hW).neg | exact Complex.conjCLE.contDiff.comp hZ
  exact su3AssembleCLM.contDiff.comp h

theorem su3PivotRebuild_contDiffOn (n : WithTop ℕ∞) :
    ContDiffOn ℝ n su3PivotRebuild (Prod.fst ⁻¹' su3PivotOpen) := by
  have hS : ContDiffOn ℝ n (fun p : SU3Column × (ℂ × ℂ) => su3PivotSection p.1)
      (Prod.fst ⁻¹' su3PivotOpen) :=
    (su3PivotSection_contDiffOn n).comp contDiff_fst.contDiffOn (fun _ h => h)
  exact hS.mul ((embeddedSU2Block_contDiff n).comp contDiff_snd).contDiffOn

noncomputable def su3PivotHomeomorph : SU3PivotTotal ≃ₜ SU3PivotBase × SU2BlockCoords where
  toEquiv := su3PivotTrivialization
  continuous_toFun := by
    change Continuous su3PivotDecode
    have h : Continuous (fun U : SU3PivotTotal => su3PivotCoordinates U.1) :=
      (su3PivotCoordinates_contDiffOn 0).continuousOn.comp_continuous continuous_subtypeVal
        (fun U => U.2.2)
    have hBase : Continuous (fun U : SU3PivotTotal => (su3PivotDecode U).1) :=
      (continuous_fst.comp h).subtype_mk
        (p := fun v : SU3Column => IsSU3UnitColumn v ∧ v ∈ su3PivotOpen)
        (fun U => (su3PivotDecode U).1.2)
    have hFiber : Continuous (fun U : SU3PivotTotal => (su3PivotDecode U).2) :=
      (continuous_snd.comp h).subtype_mk
        (p := fun p : ℂ × ℂ => ‖p.1‖^2+‖p.2‖^2=1)
        (fun U => (su3PivotDecode U).2.2)
    exact hBase.prodMk hFiber
  continuous_invFun := by
    change Continuous su3PivotEncode
    have hp : Continuous (fun p : SU3PivotBase × SU2BlockCoords => (p.1.1,p.2.1)) :=
      (continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)
    have h := (su3PivotRebuild_contDiffOn 0).continuousOn.comp_continuous hp
      (fun p => p.1.2.2)
    exact h.subtype_mk (fun p => (su3PivotEncode p).2)

end SAQG.Foundation.WessZumino
