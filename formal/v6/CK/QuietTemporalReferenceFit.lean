import CK.TransferredQuietTemporalRank
import CK.QuietSheetStaticReadings
/-! Literal quiet X_t and its source temporal launch rows on the quiet
x-sheet. Tangential and spatial second-form contractions come from
the actual static-product field identity on a neighborhood. -/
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

private def shallowQuietInclusion : Spacetime→L[ℝ]MovingInput := ContinuousLinearMap.inl ℝ Spacetime FieldOffsets

private theorem quiet_pure_chart_partial
    {f : MovingInput→ℝ} {q : Spacetime} (d : Spacetime)
    (H : DifferentiableAt ℝ f (q,0)) :
    scalarPartial f (d,0) (q,0)=fderiv ℝ (f∘shallowQuietInclusion) q d := by
  have J := (H.hasFDerivAt.comp q shallowQuietInclusion.hasFDerivAt).fderiv
  exact (congrArg (fun W : Spacetime→L[ℝ]ℝ=>W d) J).symm

private theorem quiet_temporal_mixed_metric
    (p : ChartParameters) (q : Spacetime) (R : ℝ) (i : Fin 3)
    (hκ : 0<p.κ) (hd : p.d≠0) (ha : p.a≠0) (haC : p.a^2=p.κ*p.k^2*(1+Real.cos p.θ))
    (hdC : p.d^2=3*p.κ/2) (hab : p.a^2+p.b^2=1)
    (hR : 0<R) (hx : q.2.1∈Ioo (-R) R) (hTube : ∀ u∈Ioo (-R) R,0<S p.S0 u^2-p.d^2)
    (hRad : 0≤1-(B₁ p.S0 p.d q.2.1)^2-(f₁ p.S0 p.d q.2.1)^2)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (q,0)) :
    inducedGram p.κ (movingLaboratory p) (movingU p) (movingInv p)
      (nativeQuietDirection 1 0 0 0) (quietSpatialDirection i) (q,0)=0 := by
  let v : Fin 3→QuietMaterialReference.Tangent:=![⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]
  obtain ⟨t,x,z,y⟩:=q
  have J:=actual_quiet_sheet_native_static_bilinear p t x z y R ⟨1,0,0,0⟩ (v i)
    hκ hd ha haC hdC hab hR hx hTube hRad hF
  fin_cases i <;> simpa [v,quietSpatialDirection] using J

theorem original_quiet_temporal_norm_and_spatial_launch_rows
    (p : ChartParameters) (q : Spacetime) (R : ℝ)
    (hκ : 0<p.κ) (hd : p.d≠0) (ha : p.a≠0) (haC : p.a^2=p.κ*p.k^2*(1+Real.cos p.θ))
    (hdC : p.d^2=3*p.κ/2) (hab : p.a^2+p.b^2=1)
    (hR : 0<R) (hTube : ∀ u∈Ioo (-R) R,0<S p.S0 u^2-p.d^2)
    (H : ∀ᶠ u : Spacetime in 𝓝 q,u.2.1∈Ioo (-R) R ∧
      0≤1-(B₁ p.S0 p.d u.2.1)^2-(f₁ p.S0 p.d u.2.1)^2 ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (u,0)) :
    let d:=quietSpatialDirection
    let _s:=nativeQuietDirection 1 0 0 0
    let F:=movingLaboratory p
    let U:=movingU p
    let I:=movingInv p
    let T:=offsetTangentLinear p (q,0) (timeOffsetAnchor p)
    targetPair p.κ T T= -1 ∧
      (∀ i,targetPair p.κ T (targetVelocity F U I (d i) (q,0))=0) ∧
      ∀ i j,2*targetPair p.κ T (secondForm F U I (d i) (d j) (q,0))=0 := by
  intro d s F U I T
  have hF:=H.self_of_nhds.2.2
  have E : T=targetVelocity F U I s (q,0):=
    original_temporal_time_launch_anchor_physical_rate p (q,0) hF
  rw [E]
  have Norm : targetPair p.κ (targetVelocity F U I s (q,0)) (targetVelocity F U I s (q,0))= -1 := by
    obtain ⟨t,x,z,y⟩:=q
    simpa [s,inducedGram] using actual_quiet_sheet_native_static_metric p t x z y R ⟨1,0,0,0⟩
      hκ hd ha haC hdC hab hR H.self_of_nhds.1 hTube H.self_of_nhds.2.1 hF
  have M (i : Fin 3) : inducedGram p.κ F U I s (d i) ∘ shallowQuietInclusion=ᶠ[𝓝 q]fun _=>0 :=
    H.mono fun u h=>quiet_temporal_mixed_metric p u R i hκ hd ha haC hdC hab hR h.1 hTube h.2.1 h.2.2
  have B (i j : Fin 3) : inducedGram p.κ F U I (d i) (d j)∘shallowQuietInclusion=ᶠ[𝓝 q]quietStaticSpatialComponent p i j := by
    filter_upwards [H] with u h
    obtain ⟨t,x,z,y⟩:=u
    exact actual_quiet_sheet_static_spatial_components p t x z y R i j hκ hd ha haC hdC hab hR h.1 hTube h.2.1 h.2.2
  have A (i j : MovingInput) : DifferentiableAt ℝ (inducedGram p.κ F U I i j) (q,0) :=
    (targetPair_analytic p.κ (targetVelocity_analytic hF.lab hF.compact hF.inverse i)
        (targetVelocity_analytic hF.lab hF.compact hF.inverse j)).differentiableAt
  have d0 (i : Fin 3) : d i=((d i).1,0) := by fin_cases i <;> rfl
  have M0 (i j : Fin 3) : scalarPartial (inducedGram p.κ F U I s (d i)) (d j) (q,0)=0 := by
    rw [d0 j,quiet_pure_chart_partial _ (A s (d i)),(M i).fderiv_eq (𝕜:=ℝ),fderiv_const_apply]
    rfl
  have N0 (i j : Fin 3) : scalarPartial (inducedGram p.κ F U I (d i) (d j)) s (q,0)=0 := by
    rw [show s=(timeSpacetimeRate,0) from rfl,quiet_pure_chart_partial _ (A (d i) (d j)),(B i j).fderiv_eq (𝕜:=ℝ)]
    have L : HasDerivAt (fun t : ℝ=>q+t • timeSpacetimeRate) timeSpacetimeRate 0 := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const timeSpacetimeRate).const_add q
    have C : DifferentiableAt ℝ (quietStaticSpatialComponent p i j) q := by
      unfold quietStaticSpatialComponent
      split
      · split
        · unfold S; fun_prop
        · exact differentiableAt_const _
      · exact differentiableAt_const _
    have T:=C.hasFDerivAt.comp_hasDerivAt_of_eq 0 L (by simp)
    have K : (quietStaticSpatialComponent p i j ∘ fun t : ℝ=>q+t • timeSpacetimeRate)=fun _=>quietStaticSpatialComponent p i j q := by
      funext t
      simp [quietStaticSpatialComponent,timeSpacetimeRate]
    rw [K] at T
    exact T.unique (hasDerivAt_const 0 _)
  refine ⟨Norm,fun i=>(M i).eq_of_nhds,?_⟩
  intro i j
  exact (initial_spatial_Gram_rows p.κ hF s (d i) (d j)).trans
    (by rw [M0,M0,N0];ring)

theorem original_quiet_temporal_anchor_measurements_zero
    (p : ChartParameters) (y : ℝ) (N : MaterialGramConnection.Tangent)
    (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
    (U : AnalyticAt ℝ (movingU p) (equatorAngularJet y).1)
    (M : ∀ a,AnalyticAt ℝ (movingActualMark p) (equatorAngularJet a)) :
    actualCKMap p (actualQuietCKJet y) N (timeOffsetAnchor p) 10=0 ∧
      actualCKMap p (actualQuietCKJet y) N (timeOffsetAnchor p) 11=0 := by
  let j:=(actualQuietCKJet y).angular
  have G := original_temporal_launch_gauge_preserves_actual_mark_rows p j (timeOffsetAnchor p) (M y) U
  have e : ((timeSpacetimeRate,timeOffsetAnchor p-timeOffsetAnchor p):MovingInput)=nativeQuietDirection 1 0 0 0 := by
    rw [sub_self];rfl
  rw [e] at G
  have C := actual_quiet_time_registration_zero p y ha hab M
  have E := actual_quiet_CK_Q_is_registered p y (M y)
  have P0 : covectorP (movingActualMark p) (equatorAngularJet y) (nativeQuietDirection 1 0 0 0)=0 := congrArg Prod.fst C
  have Q0 : covectorQ (movingActualMark p) equatorAngularJet y (nativeQuietDirection 1 0 0 0)=0 := congrArg Prod.snd C
  change covectorP (movingActualMark p) (equatorAngularJet y) (offsetDirection (timeOffsetAnchor p))=0 ∧
    localJetQ (movingActualMark p) j (offsetDirection (timeOffsetAnchor p))=0
  have GP : covectorP (movingActualMark p) (equatorAngularJet y) (nativeQuietDirection 1 0 0 0)=
      covectorP (movingActualMark p) (equatorAngularJet y) (offsetDirection (timeOffsetAnchor p)) := G.1
  have GQ : localJetQ (movingActualMark p) j (nativeQuietDirection 1 0 0 0)=
      localJetQ (movingActualMark p) j (offsetDirection (timeOffsetAnchor p)) := G.2
  have EQ : localJetQ (movingActualMark p) j= covectorQ (movingActualMark p) equatorAngularJet y := E
  exact ⟨GP.symm.trans P0,GQ.symm.trans (congrArg (fun L : MovingInput→L[ℝ]ℝ=>L (nativeQuietDirection 1 0 0 0)) EQ |>.trans Q0)⟩

theorem original_quiet_temporal_anchor_homogeneous_gram_readings
    (p : ChartParameters) (y : ℝ) (N : MaterialGramConnection.Tangent)
    (H1 : ∀ i,let q : MovingInput:=(materialRingPoint y,0)
      targetPair p.κ (offsetTangentLinear p q (timeOffsetAnchor p))
        (targetVelocity (movingLaboratory p) (movingU p) (movingInv p) (quietSpatialDirection i) q)=0)
    (H2 : ∀ i j,let q : MovingInput:=(materialRingPoint y,0)
      2*targetPair p.κ (offsetTangentLinear p q (timeOffsetAnchor p))
        (secondForm (movingLaboratory p) (movingU p) (movingInv p) (quietSpatialDirection i) (quietSpatialDirection j) q)=0)
    (i : Fin 10) (hi : i≠0) :
    actualCKMap p (actualQuietCKJet y) N (timeOffsetAnchor p) (Fin.castAdd 3 i)=0 := by
  let J:=actualQuietCKJet y
  let q : MovingInput:=(materialRingPoint y,0)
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

#print axioms original_quiet_temporal_norm_and_spatial_launch_rows
#print axioms original_quiet_temporal_anchor_measurements_zero
#print axioms original_quiet_temporal_anchor_homogeneous_gram_readings
end
end SAQG.Sections.Gravity.MaterialExterior
