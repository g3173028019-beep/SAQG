import CK.TemporalLaunchPrescribedDeck
/-! Physically local registered recalibration on the actual common Cauchy strip. No exterior analyticity or global artificial extension of the native chart is required. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap Metric
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024
attribute [local irreducible] literalTemporalLaunchRows analyticCKMatrix

theorem original_actual_temporal_recalibration_on_open_measured_tube
    (p : ChartParameters) (prior : JointLift→MovingInput)
    (N : JointTransverse→Tangent) (n : ℕ) (hn : n≠0) (α : ℝ)
    (completion : JointTransverse→ℝ) (seed : ℝ→FieldOffsets)
    (r₀ : ℝ) (rPos : 0<r₀)
    (S : Continuous seed)
    (A : ∀ y,let q:=quietTemporalCenter y
      let j:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs q
      AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder q) ∧
      AnalyticTangent N q ∧ AnalyticAt ℝ completion q ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) j.point ∧
      AnalyticAt ℝ (movingActualMark p) (j.point,j.spatialRate 2) ∧
      literalTemporalLaunchRows p j (N q) (seed y)=actualTemporalLaunchPrescribed n α completion q ∧
      (analyticCKMatrix p (launchRowsAtVelocity p j (seed y)) (N q)).det≠0)
    (D : ∀ (q : TemporalLaunchLateral×ℝ),q.1∈ball 0 r₀ → ∀ (v : FieldOffsets),
      let T:=temporalLaunchCoordinates
      let J:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs
      literalTemporalLaunchRows p (J (T (ParameterCircle.deck q))) (N (T (ParameterCircle.deck q)))
        (originalRegisteredOffsetTwist v)=literalTemporalLaunchRows p (J (T q)) (N (T q)) v)
    (R : ∀ q : TemporalLaunchLateral×ℝ,q.1∈ball 0 r₀ → actualTemporalLaunchPrescribed n α completion
      (temporalLaunchCoordinates (ParameterCircle.deck q))=
        actualTemporalLaunchPrescribed n α completion (temporalLaunchCoordinates q))
    (Sd : ∀ y,seed (y+2*Real.pi)=originalRegisteredOffsetTwist (seed y)) :
    ∃ ρ > (0:ℝ), ∃ V : (TemporalLaunchLateral×ℝ)→FieldOffsets,
      ∀ q∈ball (0:TemporalLaunchLateral) ρ×ˢ (univ:Set ℝ),
        AnalyticAt ℝ V q ∧
        literalTemporalLaunchRows p (actualIncomingTemporalLaunchJet prior measuredTemporalDirs (temporalLaunchCoordinates q))
          (N (temporalLaunchCoordinates q)) (V q)=actualTemporalLaunchPrescribed n α completion (temporalLaunchCoordinates q) ∧
        (q.1=0→V q=seed q.2) ∧ V (ParameterCircle.deck q)=originalRegisteredOffsetTwist (V q) := by
  classical
  let T:=temporalLaunchCoordinates
  let J:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs
  let f:=fun z : JointTransverse×FieldOffsets=>literalTemporalLaunchRows p (J z.1) (N z.1) z.2
  let F:=fun z : (TemporalLaunchLateral×ℝ)×FieldOffsets=>f (T z.1,z.2)
  let r:=fun q=>actualTemporalLaunchPrescribed n α completion (T q)
  have regular (y : ℝ) : ParameterCircle.jointLaunchRegular F r seed y := by
    let x := ((0:TemporalLaunchLateral),y)
    let q:=quietTemporalCenter y
    obtain ⟨P,N0,C,G,M,B,K⟩:=A y
    have E : T x=q:=rfl
    have X : AnalyticAt ℝ f (q,seed y) := original_actual_transferred_temporal_launch_jointly_analytic p prior
      measuredTemporalDirs N q (seed y) P N0 G M
    have PAR : AnalyticAt ℝ (fun z : (TemporalLaunchLateral×ℝ)×FieldOffsets=>(T z.1,z.2)) (x,seed y) :=
      (AnalyticAt.comp (f:=fun z : (TemporalLaunchLateral×ℝ)×FieldOffsets=>z.1) (g:=T)
        (T.analyticAt x) analyticAt_fst).prod analyticAt_snd
    have FA : AnalyticAt ℝ F (x,seed y) :=
      AnalyticAt.comp (f:=fun z : (TemporalLaunchLateral×ℝ)×FieldOffsets=>(T z.1,z.2)) (g:=f) ((E.symm ▸ X)) PAR
    have RA : AnalyticAt ℝ r x :=
      AnalyticAt.comp (f:=T) (g:=actualTemporalLaunchPrescribed n α completion)
        (E.symm ▸ source_temporal_launch_prescribed_joint_analytic n hn α completion q C) (T.analyticAt x)
    have B' : F (x,seed y)=r x := by
      change literalTemporalLaunchRows p (J (T x)) (N (T x)) (seed y)=actualTemporalLaunchPrescribed n α completion (T x)
      rw [E];exact B
    obtain ⟨V,VH⟩:=original_temporal_launch_differential_is_a_continuous_equivalence p (J q) (N q) (seed y) K
    let U : FieldOffsets→L[ℝ] ((TemporalLaunchLateral×ℝ)×FieldOffsets):=ContinuousLinearMap.inr ℝ _ _
    have D0 : HasFDerivAt (fun v : FieldOffsets=>(x,v)) U (seed y) := by
      simpa [U] using (U.hasFDerivAt (x:=seed y)).const_add (x,0)
    have D1 : (fderiv ℝ F (x,seed y)).comp U=V.toContinuousLinearMap := by
      have H := (FA.differentiableAt.hasFDerivAt.comp (seed y) D0).fderiv
      have S : (F ∘ fun v : FieldOffsets=>(x,v))=literalTemporalLaunchRows p (J q) (N q) := by
        funext v
        change literalTemporalLaunchRows p (J (T x)) (N (T x)) v=_
        rw [E]
      rw [S,VH.fderiv] at H
      exact H.symm
    exact ⟨FA,RA,B',V,D1⟩
  let Ω : Set (TemporalLaunchLateral×ℝ):=ball 0 r₀×ˢuniv
  have oΩ : IsOpen Ω:=isOpen_ball.prod isOpen_univ
  let F' : (TemporalLaunchLateral×ℝ)×FieldOffsets→FieldOffsets:=fun z=>if z.1∈Ω then F z else 0
  let r' : TemporalLaunchLateral×ℝ→FieldOffsets:=fun q=>if q∈Ω then r q else 0
  have E0 (y : ℝ) : ((0:TemporalLaunchLateral),y)∈Ω:=⟨mem_ball_self rPos,trivial⟩
  have Gr (y : ℝ) : ParameterCircle.jointLaunchRegular F' r' seed y := by
    let x:=((0:TemporalLaunchLateral),y)
    obtain ⟨A,B,E,D0,D1⟩:=regular y
    have EqF : F'=ᶠ[𝓝 (x,seed y)]F := by
      have C : ∀ᶠ z : (TemporalLaunchLateral×ℝ)×FieldOffsets in 𝓝 (x,seed y),z.1∈Ω :=
        continuous_fst.continuousAt.tendsto.eventually (oΩ.mem_nhds (E0 y))
      exact C.mono (fun z h=>ite_eq_left h)
    have o : ∀ᶠ q in 𝓝 x,q∈Ω := oΩ.mem_nhds (E0 y)
    have Eqr : r'=ᶠ[𝓝 x]r := o.mono fun q h=>ite_eq_left h
    refine ⟨A.congr EqF.symm,B.congr Eqr.symm,EqF.eq_of_nhds.trans (E.trans Eqr.eq_of_nhds.symm),D0,?_⟩
    rw [EqF.fderiv_eq (𝕜:=ℝ)]
    exact D1
  have Ωd (q : TemporalLaunchLateral×ℝ) : ParameterCircle.deck q∈Ω↔q∈Ω := by
    exact ⟨fun h=>⟨h.1,trivial⟩,fun h=>⟨h.1,trivial⟩⟩
  have D' (q : TemporalLaunchLateral×ℝ) (v : FieldOffsets) :
      F' (ParameterCircle.deck q,originalRegisteredOffsetTwist v)=F' (q,v) := by
    unfold F'
    dsimp only
    by_cases h : q∈Ω
    · rw [ite_eq_left h,ite_eq_left ((Ωd q).2 h)]
      exact D q h.1 v
    · rw [ite_eq_right h,ite_eq_right (fun d=>h ((Ωd q).1 d))]
  have R' (q : TemporalLaunchLateral×ℝ) : r' (ParameterCircle.deck q)=r' q := by
    unfold r'
    by_cases h : q∈Ω
    · rw [ite_eq_left h,ite_eq_left ((Ωd q).2 h)]
      exact R q h.1
    · rw [ite_eq_right h,ite_eq_right (fun d=>h ((Ωd q).1 d))]
  obtain ⟨ρ,V,Rρ,HV⟩:=ParameterCircle.actual_joint_launch_full_circle F' r' seed S Gr
    originalRegisteredOffsetTwist original_registered_offset_twist_involutive D' R' Sd
  refine ⟨min ρ r₀,lt_min Rρ rPos,V,?_⟩
  intro q h
  have b : dist q.1 0<min ρ r₀:=Metric.mem_ball.mp h.1
  obtain ⟨a,e,d⟩:=HV q ⟨Metric.mem_ball.mpr (lt_of_lt_of_le b (min_le_left _ _)),trivial⟩
  have O : q∈Ω := ⟨Metric.mem_ball.mpr (lt_of_lt_of_le b (min_le_right _ _)),trivial⟩
  refine ⟨a,?_,e.2,d⟩
  have g:=e.1
  unfold F' r' at g
  dsimp only at g
  rw [ite_eq_left O,ite_eq_left O] at g
  exact g

#print axioms original_actual_temporal_recalibration_on_open_measured_tube
end
end SAQG.Sections.Gravity.MaterialExterior
