import Gravity.Section09NativeVisitingPureResponse

/-! §9 ll.2784–2795 on the actual visiting pair. The upper temporal control
is the exact solved CK rate, the cofactor is evaluated on the physical
chart fields, and all lower cofactor equalities are derived from the
same measured initial jets. The same continued regular normal gauge and
prescribed metric remain inputs, as in the source. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.AnalyticCK SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialExterior SAQG.Sections.Gravity.MaterialCurl
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Operator Matrix
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

theorem actual_fourth_native_field_comp_analytic (p : ChartParameters)
    (X : TX W→MovingInput) (q : TX W) (AX : AnalyticAt ℝ X q)
    (P : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X q)) :
    AnalyticFieldAt (movingLaboratory p ∘ X) (movingU p ∘ X) (movingInv p ∘ X) q :=
  ⟨fun i=>(P.lab i).comp AX, P.compact.comp AX, P.inverse.comp AX,
    AX.continuousAt.tendsto.eventually P.inverseOn⟩

theorem original_actual_native_lower_cut_from_CK_fields
    (p : ChartParameters) (X Y : TX W→MovingInput) (N N' : TX W→Fin 9→Tangent)
    (K : Set W) (low : MaterialSameCutJets K Y X 3)
    (AX : ∀ x∈K,AnalyticAt ℝ X (0,x)) (AY : ∀ x∈K,AnalyticAt ℝ Y (0,x))
    (P : ∀ x∈K,AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X (0,x)))
    (FN : ∀ i : Fin 9,∀ x∈K,AnalyticTangent (fun q=>N q i) (0,x))
    (FN' : ∀ i : Fin 9,∀ x∈K,AnalyticTangent (fun q=>N' q i) (0,x))
    (Nlow : ∀ i,MaterialSameCutJets K (fun q=>N' q i) (fun q=>N q i) 2) :
    MaterialFourthLowerCut (fourthNativeFields p X N) (fourthNativeFields p Y N') K := by
  have Y0 (x : W) (hx : x∈K) : Y (0,x)=X (0,x) := low 0 (by decide) x hx
  have Py (x : W) (hx : x∈K) :
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (Y (0,x)) :=
    (Y0 x hx).symm ▸ P x hx
  exact ⟨fun x hx=>actual_fourth_native_field_comp_analytic p X (0,x) (AX x hx) (P x hx),
    fun x hx=>actual_fourth_native_field_comp_analytic p Y (0,x) (AY x hx) (Py x hx),
    FN,FN',fun i=>low.comp (fun z=>movingLaboratory p z i) AY AX (fun x hx=>(Py x hx).lab i),
    low.comp (movingU p) AY AX (fun x hx=>(Py x hx).compact),
    low.comp (movingInv p) AY AX (fun x hx=>(Py x hx).inverse),Nlow⟩

theorem original_actual_CK_visiting_pair_fourth_curl
    (p : ChartParameters) (X Y : TX W→MovingInput) (N N' : TX W→Fin 9→Tangent)
    {K : Set W} (OK : IsOpen K) (x : W) (hx : x∈K)
    (I : Set ℝ) (I₀ : 0∈I) (IO : IsOpen I)
    (A : ∀ t∈I,AnalyticAt ℝ X (t,x)) (A' : ∀ t∈I,AnalyticAt ℝ Y (t,x))
    (L : MaterialFourthLowerCut (fourthNativeFields p X N) (fourthNativeFields p Y N') K)
    (FX : ∀ t∈I,AnalyticFieldAt (movingLaboratory p ∘ X) (movingU p ∘ X) (movingInv p ∘ X) (t,x))
    (FY : ∀ t∈I,AnalyticFieldAt (movingLaboratory p ∘ Y) (movingU p ∘ Y) (movingInv p ∘ Y) (t,x))
    (FN : ∀ i,∀ t∈I,AnalyticTangent (fun q=>N q i) (t,x))
    (FN' : ∀ i,∀ t∈I,AnalyticTangent (fun q=>N' q i) (t,x))
    (phys : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X (0,x)))
    (j : LowerCKJet) (N₀ : Tangent) (τ : RingControls) (base : j.point=X (0,x))
    (low : ∀ n≤3,jet eₜ n Y (0,x)=jet eₜ n X (0,x))
    (four : jet eₜ 4 Y (0,x)=jet eₜ 4 X (0,x)+actualTemporalControlRate p j N₀ (τ 0,τ 1))
    (v : Fin 3→W) (Γ : MaterialSymbols (TX W))
    (hΓ : ∀ i j k,ContDiffAt ℝ ∞ (fun z=>Γ z i j k) (0,x))
    (ndM : ((fourthNativeFields p X N).normalM p.κ (fourthBasis v) (0,x)).det≠0)
    (ndC : ((fourthNativeFields p X N).C p.κ (fourthBasis v) (0,x)).det≠0)
    (ndD : ((fourthNativeFields p X N).mixedD p.κ (fourthBasis v) (0,x)).det≠0)
    (priorRows : ∀ A i j : Fin 3,targetPair p.κ (N (0,x) (Fin.natAdd 6 A))
      ((fourthNativeFields p X N).B (fourthBasis v) (0,x) i.succ j.succ)=0) :
    let S := fourthNativeFields p X N
    let T := fourthNativeFields p Y N'
    let d := fourthBasis v
    let q : TX W := (0,x)
    let Z := originalNativeFourthTangent p j N₀
    let D := S.mixedD p.κ d q
    let J := (S.projectFourth p.κ q).comp Z
    let δ := fun k=>materialD₂ (fun z=>T.C p.κ d z 0 k) eₜ eₜ q-
      materialD₂ (fun z=>S.C p.κ d z 0 k) eₜ eₜ q
    δ 0=0 ∧ ((2:ℝ) • (D *ᵥ projectSpatial δ)+J τ)=0 ∧
      materialPhysicalCurlRow d (T.C p.κ d) Γ q-materialPhysicalCurlRow d (S.C p.κ d) Γ q=
        (actualFourthJetCurlMatrix (S.C p.κ d q) D J) *ᵥ τ := by
  intro S T d q Z D J δ
  obtain ⟨M0,b0,M1,b1,M2,b2⟩ := original_actual_native_lower_Cramer_rows S T OK L p.κ v x hx
  have HM : MaterialSmoothRows (S.normalM p.κ d) q :=
    fun i j=>(native_normalM_analytic S p.κ d q (FX 0 I₀) i j (FN j 0 I₀)).contDiffAt
  have HM' : MaterialSmoothRows (T.normalM p.κ d) q :=
    fun i j=>(native_normalM_analytic T p.κ d q (FY 0 I₀) i j (FN' j 0 I₀)).contDiffAt
  have HB : ∀ j,ContDiffAt ℝ ∞ (fun z=>S.normalTT p.κ d z j) q :=
    fun j=>(native_normalTT_analytic S p.κ d q (FX 0 I₀) j (FN j 0 I₀)).contDiffAt
  have HB' : ∀ j,ContDiffAt ℝ ∞ (fun z=>T.normalTT p.κ d z j) q :=
    fun j=>(native_normalTT_analytic T p.κ d q (FY 0 I₀) j (FN' j 0 I₀)).contDiffAt
  have W := original_CK_actual_normal_TT_time_response p X Y N N' OK x hx I I₀ IO A A'
    L FX FY FN FN' phys j N₀ τ base low four v
  exact original_actual_native_Cramer_fourth_jet_to_curl S T p.κ d Γ q hΓ HM HM' HB HB'
    ndM ndC ndD M0 b0 M1 b1 M2 b2 Z τ (fun A=>W (Fin.natAdd 6 A)) priorRows

#print axioms original_actual_native_lower_cut_from_CK_fields
#print axioms original_actual_CK_visiting_pair_fourth_curl
end
end SAQG.Sections.Gravity.MaterialGramConnection
