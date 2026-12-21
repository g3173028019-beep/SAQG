import Foundation.WessZuminoSU3PoleSmooth

/-! The true stereographic product chart with the genuine embedded
SU(2) fiber over the entire sphere minus the chosen pole. Both raw
coordinate maps are smooth, and the subspace record is an actual
homeomorphism rather than an asserted fibration property. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

abbrev SU3PoleTotal := {U : Mat3 //
  U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧ su3LastColumn U ∈ su3PoleOpen}

noncomputable def su3PoleDecodeRaw (U : Mat3) : Real5 × (ℂ × ℂ) :=
  (su3Stereo (su3LastColumn U),(su3PoleFiberCoordinate U 0 0,su3PoleFiberCoordinate U 0 1))

noncomputable def su3PoleEncodeRaw (p : Real5 × (ℂ × ℂ)) : Mat3 :=
  su3PoleSection (su3StereoInv p.1) * embeddedSU2Block p.2.1 p.2.2

theorem su3PoleFiberCoordinate_exact (U : SU3PoleTotal) :
    ‖su3PoleFiberCoordinate U.1 0 0‖^2 + ‖su3PoleFiberCoordinate U.1 0 1‖^2 = 1 ∧
      su3PoleFiberCoordinate U.1 =
        embeddedSU2Block (su3PoleFiberCoordinate U.1 0 0) (su3PoleFiberCoordinate U.1 0 1) := by
  obtain ⟨z,w,hzw,he⟩ := (su3LastColumn_stabilizer_exact _
    (su3PoleFiberCoordinate_specialUnitary U.1 U.2.1 U.2.2)).mp
    (su3PoleFiberCoordinate_lastColumn U.1 U.2.1 U.2.2)
  rw [he]
  exact ⟨hzw,rfl⟩

noncomputable def su3PoleDecode (U : SU3PoleTotal) : Real5 × SU2BlockCoords :=
  ((su3PoleDecodeRaw U.1).1,⟨(su3PoleDecodeRaw U.1).2,(su3PoleFiberCoordinate_exact U).1⟩)

theorem su3PoleEncodeRaw_lastColumn (p : Real5 × (ℂ × ℂ)) :
    su3LastColumn (su3PoleEncodeRaw p) = su3StereoInv p.1 := by
  rw [su3PoleEncodeRaw,su3LastColumn_mul,embeddedSU2_lastColumn,su3MulVec_north,
    su3PoleSection_lastColumn _ (su3StereoInv_mem_pole _)]

noncomputable def su3PoleEncode (p : Real5 × SU2BlockCoords) : SU3PoleTotal :=
  ⟨su3PoleEncodeRaw (p.1,p.2.1),
    mul_mem (su3PoleSection_specialUnitary _ (su3StereoInv_unit _) (su3StereoInv_mem_pole _))
      (embeddedUnitSU2_specialUnitary _ _ p.2.2),
    (su3PoleEncodeRaw_lastColumn _).symm ▸ su3StereoInv_mem_pole _⟩

theorem su3PoleFiberCoordinate_encode (p : Real5 × (ℂ × ℂ)) :
    su3PoleFiberCoordinate (su3PoleEncodeRaw p) = embeddedSU2Block p.2.1 p.2.2 := by
  have hs := su3PoleSection_specialUnitary _ (su3StereoInv_unit p.1) (su3StereoInv_mem_pole p.1)
  have hL := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hs).1
  rw [su3PoleFiberCoordinate,su3PoleEncodeRaw_lastColumn,su3PoleEncodeRaw,← mul_assoc,hL,one_mul]

noncomputable def su3PoleEquiv : SU3PoleTotal ≃ Real5 × SU2BlockCoords where
  toFun := su3PoleDecode
  invFun := su3PoleEncode
  left_inv U := by
    apply Subtype.ext
    change su3PoleSection (su3StereoInv (su3Stereo (su3LastColumn U.1))) *
      embeddedSU2Block (su3PoleFiberCoordinate U.1 0 0) (su3PoleFiberCoordinate U.1 0 1) = U.1
    rw [su3StereoInv_stereo _ (su3LastColumn_unit U.1 U.2.1) U.2.2,
      ← (su3PoleFiberCoordinate_exact U).2,su3PoleFiberCoordinate,← mul_assoc]
    have hs := su3PoleSection_specialUnitary _ (su3LastColumn_unit U.1 U.2.1) U.2.2
    rw [Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hs).1,one_mul]
  right_inv p := by
    apply Prod.ext
    · change su3Stereo (su3LastColumn (su3PoleEncodeRaw (p.1,p.2.1))) = p.1
      rw [su3PoleEncodeRaw_lastColumn,su3Stereo_inv]
    · apply Subtype.ext
      change (su3PoleFiberCoordinate (su3PoleEncodeRaw (p.1,p.2.1)) 0 0,
        su3PoleFiberCoordinate (su3PoleEncodeRaw (p.1,p.2.1)) 0 1) = p.2.1
      rw [su3PoleFiberCoordinate_encode]
      rfl

theorem su3PoleDecodeRaw_contDiffOn (n : WithTop ℕ∞) :
    ContDiffOn ℝ n su3PoleDecodeRaw (su3LastColumn ⁻¹' su3StereoOpen) := by
  have hv : ContDiff ℝ n su3LastColumn := su3LastColumnCLM.contDiff
  have hS : ContDiffOn ℝ n (fun U => su3PoleSection (su3LastColumn U))
      (su3LastColumn ⁻¹' su3StereoOpen) :=
    (su3PoleSection_contDiffOn n).comp hv.contDiffOn (fun _ h => su3StereoOpen_in_pole _ h)
  have hR : ContDiffOn ℝ n su3PoleFiberCoordinate (su3LastColumn ⁻¹' su3StereoOpen) :=
    (daggerCLM.contDiff.comp_contDiffOn hS).mul contDiffOn_id
  exact ((su3Stereo_contDiffOn n).comp hv.contDiffOn (fun _ h => h)).prodMk
    (((su3EntryCLM 0 0).contDiff.comp_contDiffOn hR).prodMk
      ((su3EntryCLM 0 1).contDiff.comp_contDiffOn hR))

theorem su3PoleEncodeRaw_contDiff (n : WithTop ℕ∞) :
    ContDiff ℝ n su3PoleEncodeRaw := by
  have hv : ContDiff ℝ n (fun p : Real5 × (ℂ × ℂ) => su3StereoInv p.1) :=
    (su3StereoInv_contDiff n).comp contDiff_fst
  have hS : ContDiffOn ℝ n (fun p : Real5 × (ℂ × ℂ) => su3PoleSection (su3StereoInv p.1)) univ :=
    (su3PoleSection_contDiffOn n).comp hv.contDiffOn (fun _ _ => su3StereoInv_mem_pole _)
  exact (contDiffOn_univ.mp hS).mul ((embeddedSU2Block_contDiff n).comp contDiff_snd)

noncomputable def su3PoleHomeomorph : SU3PoleTotal ≃ₜ Real5 × SU2BlockCoords where
  toEquiv := su3PoleEquiv
  continuous_toFun := by
    change Continuous su3PoleDecode
    have hd : Continuous (fun U : SU3PoleTotal => su3PoleDecodeRaw U.1) :=
      (su3PoleDecodeRaw_contDiffOn 0).continuousOn.comp_continuous continuous_subtypeVal
        (fun U => (su3Latitude_lt_one _ (su3LastColumn_unit U.1 U.2.1) U.2.2).ne)
    have hB : Continuous (fun U : SU3PoleTotal => (su3PoleDecode U).2) :=
      (continuous_snd.comp hd).subtype_mk (fun U => (su3PoleDecode U).2.2)
    exact (continuous_fst.comp hd).prodMk hB
  continuous_invFun := by
    change Continuous su3PoleEncode
    have hp : Continuous (fun p : Real5 × SU2BlockCoords => (p.1,p.2.1)) :=
      continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
    exact ((su3PoleEncodeRaw_contDiff 0).continuous.comp hp).subtype_mk (fun p => (su3PoleEncode p).2)

end SAQG.Foundation.WessZumino
