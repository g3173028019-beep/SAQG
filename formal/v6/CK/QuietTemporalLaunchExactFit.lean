import CK.QuietTemporalExactControls
/-! The actual original normalized Vε fits every independent temporal
launch row at the quiet baseline of the transferred x history. The
only leftover immutable input is the freely chosen completion
reading of this explicit velocity. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietMaterialReference SAQG.Sections.Gravity.QuietAnalyticMeridian
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1024
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark

private theorem normalizedLaunch_norm_for_positive_radicand
    (κ ε : ℝ) (T Y : MaterialGramConnection.Tangent)
    (U : targetPair κ T T= -1) (O : targetPair κ T Y=0)
    (H : 0≤1+ε^2*targetPair κ Y Y) :
    targetPair κ (actualMaterialLaunchVelocity κ ε T Y) (actualMaterialLaunchVelocity κ ε T Y)= -1 := by
  let m:=actualMaterialLaunchLapse κ ε Y
  have OC := (targetPair_symm κ Y T).trans O
  have HM : m^2=1+ε^2*targetPair κ Y Y := Real.sq_sqrt H
  change targetPair κ (m • T+ε • Y) (m • T+ε • Y)=_
  rw [targetPair_add_left,targetPair_add_right,targetPair_add_right]
  simp only [original_target_pair_smul_left,original_target_pair_smul_right,U,O,OC,mul_zero,add_zero,zero_add]
  nlinarith only [HM]

private theorem quiet_zero_offset_trial_gram
    (p : ChartParameters) (j : LowerCKJet) (N : MaterialGramConnection.Tangent) (v : FieldOffsets) :
    literalTemporalLaunchRows p j N v 0=targetPair p.κ (offsetTangentLinear p j.point v) (offsetTangentLinear p j.point v) := by
  rw [original_temporal_launch_is_literal_trial_velocity_rows,←actual_CK_matrix_represents_readout,LinearMap.toMatrix'_mulVec,launchCKMap_first_row]

theorem original_quiet_transferred_x_actual_Vepsilon_fits_all_temporal_launch_rows
    (ref : Reference) (S0 : SourceRange ref) (prior : JointLift→MovingInput)
    (P : AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder (quietTemporalCenter ref.y)))
    (Q : nativeFrozenStage xOriginalOrder prior 0=ᶠ[𝓝 ((0:ℝ),angularCenter xOriginalOrder ref.y)]quietXProfile)
    (n : ℕ) (hn : n≠0) (α β : ℝ) :
    let p:=physicalQuietParams ref ref.η
    let Y:=quietHarmonicOffsetY n α β 0 0 ref.y (quietTemporalLaunchColumns ref)
    let N:=actualQuietCompletion ref ref.η
    let j:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs (quietTemporalCenter ref.y)
    let v:=fun ε=>quietNormalizedLaunchOffset p j.point ε Y
    ∀ᶠ ε in 𝓝 (0:ℝ),
      literalTemporalLaunchRows p j N (v ε)=
        originalTemporalLaunchTarget n ε α 0 ref.y (actualCKMap p j N (v ε) 12) := by
  intro p Y N j v
  let J:=actualQuietCKJet ref.y
  have j0 : j={J with sRate:=0}:=original_quiet_x_history_supplies_temporal_rank_jets prior ref.y P Q
  obtain ⟨R,hR,hTube⟩:=meridian_tube_exists ref.S0 ref.d S0.radius
  have HX (y : ℝ) : cx (materialRingPoint y,0)∈Ioo (-R) R :=
    ⟨neg_lt_zero.mpr hR,hR⟩
  have AF (y : ℝ) : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (materialRingPoint y,0) :=
    actual_moving_full_target_analytic p (moving_actual_field_analytic p R hR S0.dpos.ne' hTube _ (HX y))
  have MN (y : ℝ) : 0<normSq p.κ (lieRate (movingU p) (movingInv p) equatorAngleDirection (materialRingPoint y,0)) := by
    change 0<normSq p.κ (lieRate (movingU p) (movingInv p) (nativeQuietDirection 0 0 0 1) (materialRingPoint y,0))
    rw [literal_quiet_angular_compact_current p y (AF y).compact]
    unfold normSq
    rw [pair_conjugation _ _ _ _ _ (G_inverse 0 p.θ 0)]
    change 0<normSq p.κ (SAQG.Quantum.CompactReference.J y)
    rw [actual_J_norm]
    change 0<3*p.κ/2
    have HP : 0<p.κ:=S0.κpos
    positivity
  have M (y : ℝ) : AnalyticAt ℝ (movingActualMark p) (equatorAngularJet y) :=
    actual_moving_mark_analytic p R hR S0.dpos.ne' S0.apos.ne' S0.mix hTube
      (materialRingPoint y,0) equatorAngleDirection (HX y) (MN y)
  have H : ∀ᶠ u : Spacetime in 𝓝 (materialRingPoint ref.y),u.2.1∈Ioo (-R) R ∧
      0≤1-(B₁ p.S0 p.d u.2.1)^2-(f₁ p.S0 p.d u.2.1)^2 ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (u,0) := by
    have O : ∀ᶠ u : Spacetime in 𝓝 (materialRingPoint ref.y),u.2.1∈Ioo (-R) R :=
      (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (HX ref.y))
    exact O.mono fun u v=>⟨v,(hTube _ v).2.le,actual_moving_full_target_analytic p
      (moving_actual_field_analytic p R hR S0.dpos.ne' hTube (u,0) v)⟩
  obtain ⟨B0,B1,B2⟩:=original_quiet_temporal_norm_and_spatial_launch_rows p (materialRingPoint ref.y) R
    S0.κpos S0.dpos.ne' S0.apos.ne' S0.compact_axial S0.compact_radius S0.mix hR
    (fun u hu=>(hTube u hu).1) H
  obtain ⟨P0,Q0⟩:=original_quiet_temporal_anchor_measurements_zero p ref.y N S0.apos.ne' S0.mix (AF ref.y).compact M
  obtain ⟨EG,EP0,EP1,EP2⟩:=original_quiet_temporal_control_columns_all_rows ref R S0 hR
    (fun u hu=>⟨(hTube u hu).1,(hTube u hu).2.le⟩) (AF ref.y) M
  let U:=offsetTangentLinear p J.point (timeOffsetAnchor p)
  let W:=offsetTangentLinear p J.point Y
  have EY : actualCKMap p J N Y 0=0 := by
    change actualCKRow p J N 0 (quietHarmonicOffsetY n α β 0 0 ref.y (quietTemporalLaunchColumns ref))=0
    unfold quietHarmonicOffsetY
    rw [map_add,map_add,map_smul,map_smul,map_smul]
    change _ • actualCKMap p J N (quietTemporalLaunchColumns ref 0) 0+
      _ • actualCKMap p J N (quietTemporalLaunchColumns ref 1) 0+
      _ • actualCKMap p J N (quietTemporalLaunchColumns ref 2) 0=_
    have Z (i : Fin 3) : actualCKMap p J N (quietTemporalLaunchColumns ref i) 0=0 := EG i 0
    simp only [Z,smul_zero,add_zero]
  have O : targetPair p.κ U W=0 := by
    rw [targetPair_symm]
    have E := original_temporal_time_launch_anchor_physical_rate p J.point (AF ref.y)
    change targetPair p.κ W (actualChartVelocity p J.point (offsetDirection (timeOffsetAnchor p)))=_
    rw [E,←show actualCKMap p J N Y 0=targetPair p.κ W
      (actualChartVelocity p J.point (nativeQuietDirection 1 0 0 0)) from rfl]
    exact EY
  have scale : ∀ᶠ ε : ℝ in 𝓝 (0:ℝ),0≤1+ε^2*targetPair p.κ W W := by
    have C : ContinuousAt (fun ε : ℝ=>1+ε^2*targetPair p.κ W W) 0 := by fun_prop
    have B : 0<(fun ε : ℝ=>1+ε^2*targetPair p.κ W W) 0 := by simp
    have D : (fun ε : ℝ=>1+ε^2*targetPair p.κ W W) 0∈Ioi (0:ℝ):=B
    exact (C.eventually (isOpen_Ioi.mem_nhds D)).mono fun _ h=>h.le
  filter_upwards [scale] with ε he
  have jP : j.point=J.point := by
    have h:=congrArg LowerCKJet.point j0
    exact h
  have V : v ε=quietNormalizedLaunchOffset p J.point ε Y := by unfold v;rw [jP]
  have V0 : targetPair p.κ (offsetTangentLinear p J.point (v ε)) (offsetTangentLinear p J.point (v ε))= -1 := by
    rw [V,original_quiet_normalized_offset_is_literal_source_velocity]
    exact normalizedLaunch_norm_for_positive_radicand p.κ ε U W B0 O he
  have Pq:=original_quiet_normalized_harmonic_offset_has_prescribed_angular_flux p J N n hn α β ε 0 0 ref.y
    (quietTemporalLaunchColumns ref) P0 Q0 EP0 EP1 EP2
  have Z (i : Fin 10) (hi : i≠0) : actualCKMap p J N (timeOffsetAnchor p) (Fin.castAdd 3 i)=0 :=
    original_quiet_temporal_anchor_homogeneous_gram_readings p ref.y N B1 B2 i hi
  have Zn (i : Fin 10) (hi : i≠0) :
      actualCKMap p J N (v ε) (Fin.castAdd 3 i)=0 := by
    rw [V]
    exact original_actual_quiet_normalized_launch_preserves_homogeneous_linear_gram_rows p J N n α β ε 0 0 ref.y
      (quietTemporalLaunchColumns ref) (Fin.castAdd 3 i) (Z i hi) (fun a=>EG a i)
  have Row (i : Fin 13) (hi : i≠0) :
      literalTemporalLaunchRows p j N (v ε) i=actualCKMap p J N (v ε) i := by
    unfold literalTemporalLaunchRows
    rw [Function.update_of_ne hi,j0]
    have e₁ := launchCKMap_other_rows p {J with sRate:=0} N (v ε) (v ε) i hi
    have e₂ := launchCKMap_other_rows p J N (v ε) (v ε) i hi
    exact e₁.symm.trans e₂
  funext i
  induction i using Fin.addCases (m:=10) (n:=3) with
  | left i =>
    by_cases h : i=0
    · subst i
      rw [show Fin.castAdd 3 (0:Fin 10)=(0:Fin 13) from rfl,quiet_zero_offset_trial_gram,jP,V0]
      rfl
    · have hi : Fin.castAdd 3 i≠(0:Fin 13) := fun k=>h (Fin.castAdd_injective 10 3 k)
      rw [Row _ hi,Zn _ h]
      unfold originalTemporalLaunchTarget
      have H10 : Fin.castAdd 3 i≠(10:Fin 13) := fun h=>by
        have k : i.val=10:=congrArg Fin.val h
        omega
      have H11 : Fin.castAdd 3 i≠(11:Fin 13) := fun h=>by
        have k : i.val=11:=congrArg Fin.val h
        omega
      have H12 : Fin.castAdd 3 i≠(12:Fin 13) := fun h=>by
        have k : i.val=12:=congrArg Fin.val h
        omega
      simp only [ite_eq_right hi,ite_eq_right H10,ite_eq_right H11,ite_eq_right H12]
  | right i =>
    fin_cases i
    · change literalTemporalLaunchRows p j N (v ε) 10=_
      rw [Row 10 (by decide)]
      rw [V]
      exact Pq.1
    · change literalTemporalLaunchRows p j N (v ε) 11=_
      rw [Row 11 (by decide)]
      rw [V]
      exact Pq.2
    · change literalTemporalLaunchRows p j N (v ε) 12=actualCKMap p j N (v ε) 12
      exact Function.update_of_ne (by decide) _ _

#print axioms original_quiet_transferred_x_actual_Vepsilon_fits_all_temporal_launch_rows
end
end SAQG.Sections.Gravity.MaterialExterior
