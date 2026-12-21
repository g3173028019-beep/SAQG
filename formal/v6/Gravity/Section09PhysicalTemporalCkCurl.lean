import Gravity.Section09ActualVisitingCramerCurl

/-! Source §9: the actual pair of original physical temporal CK solutions
with only (τ₁,τ₂)t²/2 forcing changed produces the actual affine material
curl difference, without a separate imposed temporal fourth jet. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.AnalyticCK SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialExterior SAQG.Sections.Gravity.MaterialCurl
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialCKFirstOrder SAQG.Sections.Gravity.MaterialCKActualFirstOrder
open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Operator Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000

theorem original_actual_temporal_CK_controls_yield_affine_curl
    (p : ChartParameters) (g : TX StageSpace→CKForcing) (N₀ : TX StageSpace→Tangent)
    (τ : RingControls) (I : Set ℝ) (K : Set StageSpace) (I₀ : 0∈I) (IO : IsOpen I) (KO : IsOpen K)
    (X Y : TX StageSpace→MovingInput)
    (AX : AnalyticOnNhd ℝ X (I×ˢ K)) (AY : AnalyticOnNhd ℝ Y (I×ˢ K))
    (XE : ∀ q∈I×ˢ K,CKSecondOrderAt temporalStages (actualTemporalCkRhs p g N₀) X q)
    (YE : ∀ q∈I×ˢ K,CKSecondOrderAt temporalStages
      (actualTemporalCkRhs p (temporalQuadraticForcing g (τ 0,τ 1)) N₀) Y q)
    (R : ∀ q∈I×ˢ K,TemporalControlRegular p N₀ Y q)
    (FA : ∀ x∈K,AnalyticAt ℝ (flatRhs (actualTemporalCkRhs p g N₀))
      (readArgs temporalStages (state (physExt temporalStages X) (0,x))))
    (C : ∀ x∈K,X (0,x)=Y (0,x))
    (V : ∀ x∈K,readPartial X evolutionAxis (0,x)=readPartial Y evolutionAxis (0,x))
    (PX : ∀ q∈I×ˢ K,AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X q))
    (N N' : TX StageSpace→Fin 9→Tangent)
    (FN : ∀ (i : Fin 9) (q : TX StageSpace),q∈I×ˢ K→AnalyticTangent (fun z=>N z i) q)
    (FN' : ∀ (i : Fin 9) (q : TX StageSpace),q∈I×ˢ K→AnalyticTangent (fun z=>N' z i) q)
    (Nlow : ∀ i,MaterialSameCutJets K (fun q=>N' q i) (fun q=>N q i) 2)
    (x : StageSpace) (hx : x∈K) (Γ : MaterialSymbols (TX StageSpace))
    (hΓ : ∀ i j k,ContDiffAt ℝ ∞ (fun z=>Γ z i j k) (0,x))
    (ndM : ((fourthNativeFields p X N).normalM p.κ (fourthBasis temporalStages) (0,x)).det≠0)
    (ndC : ((fourthNativeFields p X N).C p.κ (fourthBasis temporalStages) (0,x)).det≠0)
    (ndD : ((fourthNativeFields p X N).mixedD p.κ (fourthBasis temporalStages) (0,x)).det≠0)
    (priorRows : ∀ A i j : Fin 3,targetPair p.κ (N (0,x) (Fin.natAdd 6 A))
      ((fourthNativeFields p X N).B (fourthBasis temporalStages) (0,x) i.succ j.succ)=0) :
    let S := fourthNativeFields p X N
    let T := fourthNativeFields p Y N'
    let d := fourthBasis temporalStages
    let q : TX StageSpace := (0,x)
    let Z := originalNativeFourthTangent p (actualTemporalHistoryLower Y q) (N₀ q)
    let D := S.mixedD p.κ d q
    let J := (S.projectFourth p.κ q).comp Z
    let δ := fun k=>materialD₂ (fun z=>T.C p.κ d z 0 k) eₜ eₜ q-
      materialD₂ (fun z=>S.C p.κ d z 0 k) eₜ eₜ q
    δ 0=0 ∧ ((2:ℝ) • (D *ᵥ projectSpatial δ)+J τ)=0 ∧
      materialPhysicalCurlRow d (T.C p.κ d) Γ q-materialPhysicalCurlRow d (S.C p.κ d) Γ q=
        (actualFourthJetCurlMatrix (S.C p.κ d q) D J) *ᵥ τ := by
  obtain ⟨L4,T4⟩ := original_actual_temporal_quadratic_controls_fourth_jet p g N₀ (τ 0,τ 1)
    I K I₀ IO KO X Y AX AY XE YE R FA C V
  have L : MaterialFourthLowerCut (fourthNativeFields p X N) (fourthNativeFields p Y N') K :=
    original_actual_native_lower_cut_from_CK_fields p X Y N N' K L4
      (fun y hy=>AX _ ⟨I₀,hy⟩) (fun y hy=>AY _ ⟨I₀,hy⟩) (fun y hy=>PX _ ⟨I₀,hy⟩)
      (fun i y hy=>FN i _ ⟨I₀,hy⟩) (fun i y hy=>FN' i _ ⟨I₀,hy⟩) Nlow
  have FX (t : ℝ) (ht : t∈I) :=
    actual_fourth_native_field_comp_analytic p X (t,x) (AX _ ⟨ht,hx⟩) (PX _ ⟨ht,hx⟩)
  have FY (t : ℝ) (ht : t∈I) :=
    actual_fourth_native_field_comp_analytic p Y (t,x) (AY _ ⟨ht,hx⟩) (R _ ⟨ht,hx⟩).field
  have Q : (actualTemporalHistoryLower Y (0,x)).point=X (0,x) := (C x hx).symm
  exact original_actual_CK_visiting_pair_fourth_curl p X Y N N' KO x hx I I₀ IO
    (fun t ht=>AX _ ⟨ht,hx⟩) (fun t ht=>AY _ ⟨ht,hx⟩) L FX FY
    (fun i t ht=>FN i _ ⟨ht,hx⟩) (fun i t ht=>FN' i _ ⟨ht,hx⟩) (PX _ ⟨I₀,hx⟩)
    (actualTemporalHistoryLower Y (0,x)) (N₀ (0,x)) τ Q (fun k hk=>L4 k hk x hx) (T4 x hx)
    temporalStages Γ hΓ ndM ndC ndD priorRows

#print axioms original_actual_temporal_CK_controls_yield_affine_curl
end
end SAQG.Sections.Gravity.MaterialGramConnection
