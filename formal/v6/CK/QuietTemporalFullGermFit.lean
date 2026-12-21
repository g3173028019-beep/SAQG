import CK.QuietTemporalLaunchExactFit
import CK.QuietNativeTemporalMark
import CK.ActualQuietTemporalControlContinuation
/-! The same original normalized temporal velocity fits on an entire quiet spatial germ. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietMaterialReference SAQG.Sections.Gravity.QuietAnalyticMeridian
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1024

theorem original_quiet_temporal_anchor_homogeneous_gram_readings_full
    (p : ChartParameters) (q0 : Spacetime) (N : MaterialGramConnection.Tangent)
    (H1 : ∀ i,let q : MovingInput:=(q0,0)
      targetPair p.κ (offsetTangentLinear p q (timeOffsetAnchor p))
        (targetVelocity (movingLaboratory p) (movingU p) (movingInv p) (quietSpatialDirection i) q)=0)
    (H2 : ∀ i j,let q : MovingInput:=(q0,0)
      2*targetPair p.κ (offsetTangentLinear p q (timeOffsetAnchor p))
        (secondForm (movingLaboratory p) (movingU p) (movingInv p) (quietSpatialDirection i) (quietSpatialDirection j) q)=0)
    (i : Fin 10) (hi : i≠0) :
    actualCKMap p (quietFullCompletionJet q0) N (timeOffsetAnchor p) (Fin.castAdd 3 i)=0 := by
  let J:=quietFullCompletionJet q0
  let q : MovingInput:=(q0,0)
  have Ax (i : Fin 3) : J.spatialRate i=quietSpatialDirection i := by fin_cases i <;> rfl
  have AS (i j : Fin 3) : J.spatialSecond i j=0:=rfl
  have Hq : J.point=q:=rfl
  have HT : actualChartVelocity p q (offsetDirection (timeOffsetAnchor p))=
      offsetTangentLinear p q (timeOffsetAnchor p):=rfl
  have ZV : actualChartVelocity p q 0=0 := by
    unfold actualChartVelocity
    apply Prod.ext
    · funext k;exact map_zero _
    · change movingInv p q*fderiv ℝ (movingU p) q 0=0
      rw [map_zero,mul_zero]
  change actualCKMap p J N (timeOffsetAnchor p) (Fin.castAdd 3 i)=0
  rw [actual_CK_map_entries,Fin.addCases_left]
  simp only [lowerGramLeft]
  induction i using Fin.addCases (m:=4) (n:=6) with
  | left i =>
    simp only [Fin.addCases_left]
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i =>
      rw [Fin.cases_succ,Ax,Hq,HT]
      exact H1 i
  | right i =>
    simp only [Fin.addCases_right,actualLowerSpatial,actualChartLowerSecond,Ax,AS,Hq,ZV,zero_add,HT]
    apply H2

theorem original_quiet_temporal_anchor_measurements_zero_full
    (p : ChartParameters) (q : Spacetime) (N : MaterialGramConnection.Tangent)
    (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
    (U : AnalyticAt ℝ (movingU p) (q,0))
    (M : let j:=(quietFullCompletionJet q).angular
      AnalyticAt ℝ (movingActualMark p) (j.q,j.qy)) :
    actualCKMap p (quietFullCompletionJet q) N (timeOffsetAnchor p) 10=0 ∧
      actualCKMap p (quietFullCompletionJet q) N (timeOffsetAnchor p) 11=0 := by
  let j:=(quietFullCompletionJet q).angular
  have G := original_temporal_launch_gauge_preserves_actual_mark_rows p j (timeOffsetAnchor p) M U
  have e : ((timeSpacetimeRate,timeOffsetAnchor p-timeOffsetAnchor p):MovingInput)=nativeQuietDirection 1 0 0 0 := by
    rw [sub_self];rfl
  rw [e] at G
  obtain ⟨P,Q⟩:=original_actual_quiet_temporal_direction_mark_rows_vanish p j ha hab M U
  exact ⟨G.1.symm.trans P,G.2.symm.trans Q⟩

private theorem original_positive_radicand_is_enough_for_launch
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

/-- All mandatory initial data, not just the center circle: the actual
quiet x-sheet, the continued actual E1,E2,E3, one physical quadratic
norm, six second-form and three mixed rows, and both mark rows. -/
theorem original_quiet_temporal_full_spatial_germ_fits_literal_Vepsilon
    (p : ChartParameters) (q : Spacetime) (R : ℝ) (N : MaterialGramConnection.Tangent)
    (n : ℕ) (hn : n≠0) (α β : ℝ) (c : Fin 3→ℝ)
    (hκ : 0<p.κ) (hd : p.d≠0) (ha : p.a≠0) (haC : p.a^2=p.κ*p.k^2*(1+Real.cos p.θ))
    (hdC : p.d^2=3*p.κ/2) (hab : p.a^2+p.b^2=1)
    (hR : 0<R) (hTube : ∀ u∈Ioo (-R) R,0<S p.S0 u^2-p.d^2)
    (H : ∀ᶠ u : Spacetime in 𝓝 q,u.2.1∈Ioo (-R) R ∧
      0≤1-(B₁ p.S0 p.d u.2.1)^2-(f₁ p.S0 p.d u.2.1)^2 ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (u,0))
    (M : let a:=(quietFullCompletionJet q).angular
      AnalyticAt ℝ (movingActualMark p) (a.q,a.qy))
    (D : (analyticCKMatrix p (quietFullCompletionJet q) N).det≠0) :
    let j:=quietFullCompletionJet q
    let E:=fun i=>actualContinuedQuietTemporalControl p j N i (c i)
    let Y:=quietHarmonicOffsetY n α β q.2.1 q.2.2.1 q.2.2.2 E
    let v:=fun ε=>quietNormalizedLaunchOffset p j.point ε Y
    ∀ ε : ℝ, 0≤1+ε^2*targetPair p.κ (offsetTangentLinear p j.point Y) (offsetTangentLinear p j.point Y) →
      literalTemporalLaunchRows p j N (v ε)=originalTemporalLaunchTarget n ε α q.2.1 q.2.2.2
        (actualCKMap p j N (v ε) 12) := by
  intro j E Y v ε rad
  obtain ⟨B0,B1,B2⟩:=original_quiet_temporal_norm_and_spatial_launch_rows p q R hκ hd ha haC hdC hab hR hTube H
  obtain ⟨P0,Q0⟩:=original_quiet_temporal_anchor_measurements_zero_full p q N ha hab H.self_of_nhds.2.2.compact M
  have C (i : Fin 3) : actualCKMap p j N (E i)=quietTemporalControlReadings i (c i) :=
    original_actual_continued_quiet_normal_columns_read p j N i (c i) D
  have C0 (i : Fin 3) (k : Fin 10) : actualCKMap p j N (E i) (Fin.castAdd 3 k)=0 := by
    rw [C]; exact Fin.addCases_left k
  have E0 : actualCKMap p j N (E 0) 10=1 ∧ actualCKMap p j N (E 0) 11=0 := by rw [C]; exact ⟨rfl,rfl⟩
  have E1 : actualCKMap p j N (E 1) 10=0 ∧ actualCKMap p j N (E 1) 11=1 := by rw [C]; exact ⟨rfl,rfl⟩
  have E2 : actualCKMap p j N (E 2) 10=0 ∧ actualCKMap p j N (E 2) 11=0 := by rw [C]; exact ⟨rfl,rfl⟩
  let U:=offsetTangentLinear p j.point (timeOffsetAnchor p)
  let W:=offsetTangentLinear p j.point Y
  have Y0 : actualCKMap p j N Y 0=0 := by
    change actualCKRow p j N 0 (quietHarmonicOffsetY n α β q.2.1 q.2.2.1 q.2.2.2 E)=0
    unfold quietHarmonicOffsetY
    rw [map_add,map_add,map_smul,map_smul,map_smul]
    change _ • actualCKMap p j N (E 0) 0+_ • actualCKMap p j N (E 1) 0+_ • actualCKMap p j N (E 2) 0=_
    have Z (i : Fin 3) : actualCKMap p j N (E i) 0=0 := C0 i 0
    simp only [Z,smul_zero,add_zero]
  have O : targetPair p.κ U W=0 := by
    rw [targetPair_symm]
    let s:=nativeQuietDirection 1 0 0 0
    change targetPair p.κ W (actualChartVelocity p j.point (offsetDirection (timeOffsetAnchor p)))=_
    rw [original_temporal_time_launch_anchor_physical_rate p j.point H.self_of_nhds.2.2]
    exact Y0
  have V0 : targetPair p.κ (offsetTangentLinear p j.point (v ε)) (offsetTangentLinear p j.point (v ε))= -1 := by
    unfold v
    rw [original_quiet_normalized_offset_is_literal_source_velocity]
    exact original_positive_radicand_is_enough_for_launch p.κ ε U W B0 O rad
  have Pq:=original_quiet_normalized_harmonic_offset_has_prescribed_angular_flux p j N n hn α β ε
    q.2.1 q.2.2.1 q.2.2.2 E P0 Q0 E0 E1 E2
  have Zn (i : Fin 10) (hi : i≠0) : actualCKMap p j N (v ε) (Fin.castAdd 3 i)=0 :=
    original_actual_quiet_normalized_launch_preserves_homogeneous_linear_gram_rows p j N n α β ε
      q.2.1 q.2.2.1 q.2.2.2 E (Fin.castAdd 3 i)
      (original_quiet_temporal_anchor_homogeneous_gram_readings_full p q N B1 B2 i hi) (fun a=>C0 a i)
  have Row (i : Fin 13) (hi : i≠0) :
      literalTemporalLaunchRows p j N (v ε) i=actualCKMap p j N (v ε) i :=
    Function.update_of_ne hi _ _
  funext i
  induction i using Fin.addCases (m:=10) (n:=3) with
  | left i =>
    by_cases h : i=0
    · subst i
      rw [show Fin.castAdd 3 (0:Fin 10)=(0:Fin 13) from rfl,original_temporal_launch_is_literal_trial_velocity_rows,
        ←actual_CK_matrix_represents_readout,LinearMap.toMatrix'_mulVec,launchCKMap_first_row,V0]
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
      exact Pq.1
    · change literalTemporalLaunchRows p j N (v ε) 11=_
      rw [Row 11 (by decide)]
      exact Pq.2
    · change literalTemporalLaunchRows p j N (v ε) 12=actualCKMap p j N (v ε) 12
      exact Function.update_of_ne (by decide) _ _

#print axioms original_quiet_temporal_anchor_homogeneous_gram_readings_full
#print axioms original_quiet_temporal_anchor_measurements_zero_full
#print axioms original_quiet_temporal_full_spatial_germ_fits_literal_Vepsilon
end
end SAQG.Sections.Gravity.MaterialExterior
