import CK.TemporalLaunchLiteralCompletion
/-! Actual source completion and its literal quiet trial velocity are
jointly analytic near the registered quiet ring. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticMeridian SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap Metric
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1024
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark

private theorem temporal_ref_lower_joint_analytic (q : JointTransverse) :
    AnalyticCKJetAt quietTemporalReferenceLower q := by
  have A : AnalyticAt ℝ (fun z : JointTransverse=>z.1) q := analyticAt_fst
  have B : AnalyticAt ℝ (fun z : JointTransverse=>z.1.1) q := analyticAt_fst.comp A
  have C : AnalyticAt ℝ (fun z : JointTransverse=>z.1.2.1) q := analyticAt_fst.comp (analyticAt_snd.comp A)
  have D : AnalyticAt ℝ (fun z : JointTransverse=>z.1.2.2) q := analyticAt_snd.comp (analyticAt_snd.comp A)
  have K : AnalyticAt ℝ (fun z=> (quietTemporalReferenceLower z).point) q :=
    ((analyticAt_const : AnalyticAt ℝ (fun _ : JointTransverse=>(0:ℝ)) q).prod (B.prod (C.prod D))).prod analyticAt_const
  exact ⟨K,analyticAt_const,fun _=>analyticAt_const,fun _ _=>analyticAt_const,fun _=>analyticAt_const⟩

private theorem temporal_ref_completion_field_analytic (ref : Reference) (S : SourceRange ref) (q : JointTransverse) :
    AnalyticTangent (originalQuietTemporalCompletionField ref) q := by
  have D : AnalyticAt ℝ (fun z : JointTransverse=>z.1.2.2) q :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have H:=original_all_quiet_physical_seeds_analytic ref S 2 q.1.2.2
  exact ⟨fun i=>AnalyticAt.comp (f:=fun z : JointTransverse=>z.1.2.2)
    (g:=fun y=>(quietPhysicalSeed ref 2 y).1 i) (H.1 i) D,
    AnalyticAt.comp (f:=fun z : JointTransverse=>z.1.2.2) (g:=fun y=>(quietPhysicalSeed ref 2 y).2) H.2 D⟩

private theorem temporal_ref_control_analytic
    (ref : Reference) (S : SourceRange ref) (y : ℝ)
    (A : let p:=physicalQuietParams ref ref.η
      let j:=quietTemporalReferenceLower (quietTemporalCenter y)
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) j.point)
    (M : let p:=physicalQuietParams ref ref.η
      let j:=quietTemporalReferenceLower (quietTemporalCenter y)
      AnalyticAt ℝ (movingActualMark p) (j.point,j.spatialRate 2)) (i : Fin 3) :
    AnalyticAt ℝ (fun z=>quietTemporalReferenceControls ref z i) (quietTemporalCenter y) := by
  let p:=physicalQuietParams ref ref.η
  let x:=quietTemporalCenter y
  let j:=quietTemporalReferenceLower
  let N:=originalQuietTemporalCompletionField ref
  have T:=temporal_ref_lower_joint_analytic x
  have NA:=temporal_ref_completion_field_analytic ref S x
  have R : (analyticCKMatrix p (j x) (N x)).det≠0 :=
    literal_quiet_reference_CK_nonsingular (quietRefAt ref y) (original_quiet_ring_ref_range ref S y)
  have FY : AnalyticAt ℝ (fun z : JointTransverse=>z.1.2.2) x:=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have I : AnalyticAt ℝ (quietTemporalReferenceControlLastReading ref i) y :=
    targetPair_analytic ref.κ (original_all_quiet_physical_seeds_analytic ref S i y)
      (original_all_quiet_physical_seeds_analytic ref S 2 y)
  let C : JointTransverse→ℝ:=fun z=>quietTemporalReferenceControlLastReading ref i z.1.2.2
  have CA : AnalyticAt ℝ C x :=
    AnalyticAt.comp (f:=fun z : JointTransverse=>z.1.2.2) (g:=quietTemporalReferenceControlLastReading ref i) I FY
  exact original_continued_quiet_normal_columns_joint_analytic p j N i C T NA CA A M R

private theorem temporal_quiet_harmonic_is_analytic
    (n : ℕ) (α β : ℝ) (x : JointTransverse) (E : JointTransverse→Fin 3→FieldOffsets)
    (EY : ∀ i,AnalyticAt ℝ (fun z=>E z i) x) :
    AnalyticAt ℝ (fun z : JointTransverse=>quietHarmonicOffsetY n α β z.1.1 z.1.2.1 z.1.2.2 (E z)) x := by
  have FY : AnalyticAt ℝ (fun z : JointTransverse=>z.1.2.2) x :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have FX : AnalyticAt ℝ (fun z : JointTransverse=>z.1.1) x:=analyticAt_fst.comp analyticAt_fst
  have FZ : AnalyticAt ℝ (fun z : JointTransverse=>z.1.2.1) x:=analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
  have S1 : AnalyticAt ℝ (fun z : JointTransverse=>1+α*z.1.1) x:=analyticAt_const.add (analyticAt_const.mul FX)
  have S2 : AnalyticAt ℝ (fun z : JointTransverse=>(n:ℝ)*z.1.2.2) x:=analyticAt_const.mul FY
  have A0 : AnalyticAt ℝ (fun z : JointTransverse=>sourceTLaunch n 1 α z.1.1 z.1.2.2) x := by
    unfold sourceTLaunch launchHarmonic
    exact analyticAt_const.mul ((S1.mul (Real.analyticAt_cos.comp S2)).div_const (c:=(n:ℝ)))
  have A1 : AnalyticAt ℝ (fun z : JointTransverse=>(1+α*z.1.1)*Real.sin ((n:ℝ)*z.1.2.2)) x :=
    S1.mul (Real.analyticAt_sin.comp S2)
  have A2 : AnalyticAt ℝ (fun z : JointTransverse=>β*z.1.2.1) x:=analyticAt_const.mul FZ
  exact ((A0.smul (EY 0)).add (A1.smul (EY 1))).add (A2.smul (EY 2))

private theorem temporal_reference_harmonic_analytic
    (ref : Reference) (S : SourceRange ref) (n : ℕ) (α β y : ℝ)
    (A : let p:=physicalQuietParams ref ref.η
      let j:=quietTemporalReferenceLower (quietTemporalCenter y)
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) j.point)
    (M : let p:=physicalQuietParams ref ref.η
      let j:=quietTemporalReferenceLower (quietTemporalCenter y)
      AnalyticAt ℝ (movingActualMark p) (j.point,j.spatialRate 2)) :
    AnalyticAt ℝ (fun z : JointTransverse=>quietHarmonicOffsetY n α β z.1.1 z.1.2.1 z.1.2.2 (quietTemporalReferenceControls ref z))
      (quietTemporalCenter y) :=
  temporal_quiet_harmonic_is_analytic n α β (quietTemporalCenter y) (quietTemporalReferenceControls ref)
    (temporal_ref_control_analytic ref S y A M)

private theorem temporal_trial_quadratic_weight_analytic
    (p : ChartParameters) (x : JointTransverse) (pos : JointTransverse→MovingInput) (Y : JointTransverse→FieldOffsets)
    (P : AnalyticAt ℝ pos x) (J : AnalyticAt ℝ Y x)
    (A : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (pos x)) :
    AnalyticAt ℝ (fun z=>targetPair p.κ (offsetTangentLinear p (pos z) (Y z)) (offsetTangentLinear p (pos z) (Y z))) x := by
  have E : AnalyticAt ℝ (fun z=>offsetDirection (Y z)) x :=
    (analyticAt_const : AnalyticAt ℝ (fun _ : JointTransverse=>(0:Spacetime)) x).prod J
  have W : AnalyticTangent (fun z=>offsetTangentLinear p (pos z) (Y z)) x :=
    targetVelocity_of_analytic_jet A P E
  exact targetPair_analytic p.κ W W

private theorem actual_scalar_lapse_analytic
    (x : JointTransverse) (ε N : JointTransverse→ℝ) (Y : JointTransverse→FieldOffsets) (u : FieldOffsets)
    (E : AnalyticAt ℝ ε x) (A : AnalyticAt ℝ N x) (B : AnalyticAt ℝ Y x)
    (H : 0<1+ε x^2*N x) :
    AnalyticAt ℝ (fun z=>Real.sqrt (1+ε z^2*N z) • u+ε z • Y z) x := by
  let Rad := fun z=>1+ε z^2*N z
  have R : AnalyticAt ℝ Rad x := analyticAt_const.add ((E.pow 2).mul A)
  have T : AnalyticAt ℝ (fun z=>Real.sqrt (Rad z)) x :=
    AnalyticAt.comp (f:=Rad) (g:=Real.sqrt) (positive_sqrt_analytic _ H) R
  exact (T.smul (analyticAt_const : AnalyticAt ℝ (fun _ : JointTransverse=>u) x)).add (E.smul B)

private theorem original_literal_temporal_trial_joint_analytic_at_quiet_center
    (ref : Reference) (S : SourceRange ref) (n : ℕ) (α β y : ℝ)
    (A : let p:=physicalQuietParams ref ref.η
      let j:=quietTemporalReferenceLower (quietTemporalCenter y)
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) j.point)
    (M : let p:=physicalQuietParams ref ref.η
      let j:=quietTemporalReferenceLower (quietTemporalCenter y)
      AnalyticAt ℝ (movingActualMark p) (j.point,j.spatialRate 2)) :
    AnalyticAt ℝ (literalQuietTemporalTrialOffsets ref n α β) (quietTemporalCenter y) := by
  let p:=physicalQuietParams ref ref.η
  let x:=quietTemporalCenter y
  let pos:=fun z=>(quietTemporalReferenceLower z).point
  let Y:=fun z : JointTransverse=>quietHarmonicOffsetY n α β z.1.1 z.1.2.1 z.1.2.2 (quietTemporalReferenceControls ref z)
  have YA : AnalyticAt ℝ Y x := temporal_reference_harmonic_analytic ref S n α β y A M
  have P : AnalyticAt ℝ pos x := (temporal_ref_lower_joint_analytic x).point
  have N:=temporal_trial_quadratic_weight_analytic p x pos Y P YA A
  have EE : AnalyticAt ℝ (fun z : JointTransverse=>z.2.2.1) x:=analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  exact actual_scalar_lapse_analytic x (fun z=>z.2.2.1) _ Y (timeOffsetAnchor p) EE N YA (by simp [x,quietTemporalCenter])

theorem original_literal_temporal_trial_and_completion_jointly_analytic_at_quiet_center
    (ref : Reference) (S : SourceRange ref) (n : ℕ) (α β y : ℝ)
    (A : let p:=physicalQuietParams ref ref.η
      let j:=quietTemporalReferenceLower (quietTemporalCenter y)
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) j.point)
    (M : let p:=physicalQuietParams ref ref.η
      let j:=quietTemporalReferenceLower (quietTemporalCenter y)
      AnalyticAt ℝ (movingActualMark p) (j.point,j.spatialRate 2)) :
    AnalyticAt ℝ (literalQuietTemporalTrialOffsets ref n α β) (quietTemporalCenter y) ∧
    AnalyticAt ℝ (originalQuietTemporalLaunchCompletion ref n α β) (quietTemporalCenter y) := by
  let p:=physicalQuietParams ref ref.η
  let x:=quietTemporalCenter y
  let j:=quietTemporalReferenceLower
  let N:=originalQuietTemporalCompletionField ref
  have T:=temporal_ref_lower_joint_analytic x
  have NA:=temporal_ref_completion_field_analytic ref S x
  have V:=original_literal_temporal_trial_joint_analytic_at_quiet_center ref S n α β y A M
  refine ⟨V,?_⟩
  have Vdir : AnalyticAt ℝ (fun z=>offsetDirection (literalQuietTemporalTrialOffsets ref n α β z)) x :=
    (analyticAt_const : AnalyticAt ℝ (fun _ : JointTransverse=>(0:Spacetime)) x).prod V
  have L : AnalyticTangent (fun z=>actualChartVelocity p (j z).point (offsetDirection (literalQuietTemporalTrialOffsets ref n α β z))) x :=
    targetVelocity_of_analytic_jet A T.point Vdir
  have eq : originalQuietTemporalLaunchCompletion ref n α β =
      fun z=>targetPair p.κ (actualChartVelocity p (j z).point (offsetDirection (literalQuietTemporalTrialOffsets ref n α β z))) (N z) := by
    funext z
    unfold originalQuietTemporalLaunchCompletion
    rw [actual_CK_map_entries]
    rfl
  rw [eq]
  exact targetPair_analytic p.κ L NA

theorem original_literal_temporal_completion_jointly_analytic_at_quiet_center
    (ref : Reference) (S : SourceRange ref) (n : ℕ) (α β y : ℝ)
    (A : let p:=physicalQuietParams ref ref.η
      let j:=quietTemporalReferenceLower (quietTemporalCenter y)
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) j.point)
    (M : let p:=physicalQuietParams ref ref.η
      let j:=quietTemporalReferenceLower (quietTemporalCenter y)
      AnalyticAt ℝ (movingActualMark p) (j.point,j.spatialRate 2)) :
    AnalyticAt ℝ (originalQuietTemporalLaunchCompletion ref n α β) (quietTemporalCenter y) :=
  (original_literal_temporal_trial_and_completion_jointly_analytic_at_quiet_center ref S n α β y A M).2

#print axioms original_literal_temporal_trial_and_completion_jointly_analytic_at_quiet_center
#print axioms original_literal_temporal_completion_jointly_analytic_at_quiet_center
end
end SAQG.Sections.Gravity.MaterialExterior
