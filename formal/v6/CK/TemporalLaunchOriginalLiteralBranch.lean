import CK.TemporalLaunchLiteralCompletionAnalytic
import CK.TemporalLaunchLiteralCompletionDeck
/-! Native temporal launch on the actual transferred x-tube, with the
manuscript's completion chosen to give the literal quiet harmonic
normalized velocity. The choice is not an unspecified periodic scalar. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap Metric
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 1024

theorem original_actual_t_launch_on_transferred_x_with_literal_completion
    (ref : Reference) (S : SourceRange ref) (prior : JointLift→MovingInput)
    (n : ℕ) (hn : n≠0) (α β r₀ : ℝ) (rPos : 0<r₀)
    (Q0 : ∀ y,nativeFrozenStage xOriginalOrder prior 0=ᶠ[𝓝 ((0:ℝ),angularCenter xOriginalOrder y)]quietXProfile)
    (H : ∀ q : TemporalLaunchLateral×ℝ,q.1∈ball 0 r₀ →
      let p:=physicalQuietParams ref ref.η
      let x:=temporalLaunchCoordinates q
      let J:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs x
      AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder x) ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) J.point ∧
      AnalyticAt ℝ (movingActualMark p) (J.point,J.spatialRate 2) ∧
      ((fun z=>actualIncomingPosition tOriginalOrder prior (nextCauchyAngularDeck z))=ᶠ[𝓝 x]
        fun z=>registeredDeck (actualIncomingPosition tOriginalOrder prior z)) ∧
      (∀ v,DeckLowerAdmissibility p (launchRowsAtVelocity p J v)))
    (QH : ∀ q : TemporalLaunchLateral×ℝ,q.1∈ball 0 r₀ →
      let p:=physicalQuietParams ref ref.η
      let x:=temporalLaunchCoordinates q
      let J:=quietTemporalReferenceLower x
      DeckLowerAdmissibility p J ∧ (analyticCKMatrix p J (originalQuietTemporalCompletionField ref x)).det≠0) :
    let p:=physicalQuietParams ref ref.η
    ∃ ρ > (0:ℝ), ∃ V : (TemporalLaunchLateral×ℝ)→FieldOffsets,
      ∀ q∈ball (0:TemporalLaunchLateral) ρ×ˢ(univ:Set ℝ),
        let x:=temporalLaunchCoordinates q
        let J:=actualIncomingTemporalLaunchJet prior measuredTemporalDirs x
        AnalyticAt ℝ V q ∧
        literalTemporalLaunchRows p J (originalQuietTemporalCompletionField ref x) (V q)=
          actualTemporalLaunchPrescribed n α (originalQuietTemporalLaunchCompletion ref n α β) x ∧
        (q.1=0→V q=timeOffsetAnchor p) ∧
        V (ParameterCircle.deck q)=originalRegisteredOffsetTwist (V q) := by
  classical
  intro p
  let T:=temporalLaunchCoordinates
  let U : Set JointTransverse:=(fun z=> (T.symm z).1)⁻¹' (ball 0 r₀)
  have openU : IsOpen U := isOpen_ball.preimage (continuous_fst.comp T.symm.continuous)
  have Ueq (q : TemporalLaunchLateral×ℝ) : T q∈U↔q.1∈ball 0 r₀ := by
    change (T.symm (T q)).1∈ball 0 r₀ ↔_
    rw [T.symm_apply_apply]
  have UC (y : ℝ) : quietTemporalCenter y∈U :=
    (Ueq ((0:TemporalLaunchLateral),y)).2 (mem_ball_self rPos)
  let c:=originalQuietTemporalLaunchCompletion ref n α β
  let c' : JointTransverse→ℝ:=fun z=>if z∈U then c z else 0
  have CG (y : ℝ) : c'=ᶠ[𝓝 (quietTemporalCenter y)]c := by
    have O : ∀ᶠ z in 𝓝 (quietTemporalCenter y),z∈U:=openU.mem_nhds (UC y)
    exact O.mono (fun z h=>ite_eq_left h)
  have C0 (y : ℝ) : c' (quietTemporalCenter y)=actualCKMap p
      (actualIncomingTemporalLaunchJet prior measuredTemporalDirs (quietTemporalCenter y))
      (originalQuietTemporalCompletionField ref (quietTemporalCenter y)) (timeOffsetAnchor p) 12 := by
    rw [(CG y).eq_of_nhds]
    exact original_quiet_temporal_launch_chosen_completion_has_exact_center_reading ref prior n α β y
      (H ((0:TemporalLaunchLateral),y) (mem_ball_self rPos)).1 (Q0 y)
  have CA (y : ℝ) : AnalyticAt ℝ c' (quietTemporalCenter y) := by
    obtain ⟨A,D⟩:=QH ((0:TemporalLaunchLateral),y) (mem_ball_self rPos)
    exact (original_literal_temporal_completion_jointly_analytic_at_quiet_center ref S n α β y A.fields
      A.marked.self_of_nhds.1).congr (CG y).symm
  have Ud (z : JointTransverse) : nextCauchyAngularDeck z∈U↔z∈U := by
    let q:=T.symm z
    have eq : T q=z := T.apply_symm_apply z
    have Q := original_temporal_launch_coordinates_carry_angular_deck q
    change T (ParameterCircle.deck q)=nextCauchyAngularDeck (T q) at Q
    rw [←eq,←Q,Ueq,Ueq]
    rfl
  have CD (z : JointTransverse) : c' (nextCauchyAngularDeck z)=c' z := by
    by_cases h : z∈U
    · have hd := (Ud z).2 h
      change (if nextCauchyAngularDeck z∈U then c (nextCauchyAngularDeck z) else 0)=
        (if z∈U then c z else 0)
      rw [ite_eq_left hd,ite_eq_left h]
      let q:=T.symm z
      have eq : T q=z := T.apply_symm_apply z
      obtain ⟨Q,D⟩:=QH q ((Ueq q).1 (eq.symm ▸ h))
      obtain ⟨Qd,Dd⟩:=QH (ParameterCircle.deck q) ((Ueq q).1 (eq.symm ▸ h))
      have J : T (ParameterCircle.deck q)=nextCauchyAngularDeck z := by
        rw [original_temporal_launch_coordinates_carry_angular_deck,eq]
      rw [eq] at Q D
      rw [J] at Dd
      exact original_literal_quiet_temporal_completion_returns_on_registered_chart ref n α β z Q D Dd
    · have hd : ¬nextCauchyAngularDeck z∈U:=fun z=>h ((Ud _).1 z)
      change (if nextCauchyAngularDeck z∈U then c (nextCauchyAngularDeck z) else 0)=
        (if z∈U then c z else 0)
      rw [ite_eq_right hd,ite_eq_right h]
  obtain ⟨ρ,Rρ,V,HV⟩:=original_actual_transferred_t_launch_on_uniform_native_tube
    ref S prior n hn α c' r₀ rPos Q0 C0 CA CD H
  refine ⟨min ρ r₀,lt_min Rρ rPos,V,?_⟩
  intro q h
  have b : dist q.1 0<min ρ r₀:=Metric.mem_ball.mp h.1
  obtain ⟨A,E,B,D⟩:=HV q ⟨Metric.mem_ball.mpr (lt_of_lt_of_le b (min_le_left _ _)),trivial⟩
  have o : T q∈U:=(Ueq q).2 (Metric.mem_ball.mpr (lt_of_lt_of_le b (min_le_right _ _)))
  have C : c' (T q)=c (T q):=ite_eq_left o
  unfold actualTemporalLaunchPrescribed at E
  change _=originalTemporalLaunchTarget n _ α _ _ (c' (T q)) at E
  rw [C] at E
  exact ⟨A,E,B,D⟩

#print axioms original_actual_t_launch_on_transferred_x_with_literal_completion
end
end SAQG.Sections.Gravity.MaterialExterior
