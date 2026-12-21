import Gravity.Section09NativeActualLowerRows
import Gravity.Section09NativeSecondFormTimeSlice
import Gravity.Section09ActualPureNormalResponse
import Gravity.Section09CKPhysicalBttBridge

/-! Bind the actual visiting CK fourth-jet input, genuine B_tt time slice,
and moving corrected-normal pairing. This supplies the pure time response
consumed by the verified native Cramer-curl identity. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.AnalyticCK SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialExterior SAQG.Sections.Gravity.MaterialCurl
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

def fourthNativeFields (p : ChartParameters) (X : TX W→MovingInput) (N : TX W→Fin 9→Tangent) :
    MaterialFourthHistoryFields (TX W) where
  F := movingLaboratory p ∘ X
  U := movingU p ∘ X
  Ui := movingInv p ∘ X
  N := N

private theorem iterations_project {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A→L[ℝ]B)
    {f : ℝ→A} {t : ℝ} (H : ContDiffAt ℝ 2 f t) :
    iteratedDeriv 2 (fun s=>L (f s)) t=L (iteratedDeriv 2 f t) := by
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  exact congrArg (fun J : (ℝ [×2]→L[ℝ]B)=>J (fun _=>1))
    (L.iteratedFDeriv_comp_left H le_rfl)

private theorem slice_analytic {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] {F : TX W→A} {t : ℝ} {x : W}
    (a : AnalyticAt ℝ F (t,x)) : AnalyticAt ℝ (fun s=>F (s,x)) t := by
  have L : AnalyticAt ℝ (fun s : ℝ=>(s,x)) t := analyticAt_id.prod analyticAt_const
  exact AnalyticAt.comp (f:=fun s : ℝ=>(s,x)) (g:=F) (x:=t) a L

theorem original_CK_actual_normal_TT_time_response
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
    (v : Fin 3→W) (i : Fin 9) :
    let S := fourthNativeFields p X N
    let T := fourthNativeFields p Y N'
    let d := fourthBasis v
    let q : TX W := (0,x)
    materialD₂ (fun z=>T.normalTT p.κ d z i) eₜ eₜ q-
      materialD₂ (fun z=>S.normalTT p.κ d z i) eₜ eₜ q =
        -2*targetPair p.κ (originalNativeFourthTangent p j N₀ τ) (N q i) := by
  intro S T d q
  let B : TX W→Tangent := secondForm S.F S.U S.Ui eₜ eₜ
  let B' : TX W→Tangent := secondForm T.F T.U T.Ui eₜ eₜ
  let b := fun t : ℝ=>B (t,x)
  let b' := fun t : ℝ=>B' (t,x)
  let n := fun t : ℝ=>N (t,x) i
  let n' := fun t : ℝ=>N' (t,x) i
  let Z := originalNativeFourthTangent p j N₀ τ
  have HB (t : ℝ) (ht : t∈I) : AnalyticTangent B (t,x) :=
    secondForm_analytic (FX t ht).lab (FX t ht).compact (FX t ht).inverse eₜ eₜ
  have HB' (t : ℝ) (ht : t∈I) : AnalyticTangent B' (t,x) :=
    secondForm_analytic (FY t ht).lab (FY t ht).compact (FY t ht).inverse eₜ eₜ
  have AB : ContDiffAt ℝ 2 b 0 :=
    (slice_analytic (analyticAt_of_material_tangent (HB 0 I₀))).contDiffAt
  have AB' : ContDiffAt ℝ 2 b' 0 :=
    (slice_analytic (analyticAt_of_material_tangent (HB' 0 I₀))).contDiffAt
  have AN : ContDiffAt ℝ 2 n 0 :=
    (slice_analytic (analyticAt_of_material_tangent (FN i 0 I₀))).contDiffAt
  have AN' : ContDiffAt ℝ 2 n' 0 :=
    (slice_analytic (analyticAt_of_material_tangent (FN' i 0 I₀))).contDiffAt
  have Bcut : MaterialSameCutJets K B' B 1 :=
    original_actual_B_lower_cut_jets OK 1 T.F S.F T.U T.Ui S.U S.Ui .temporal .temporal
      L.F L.U L.Ui L.FT L.FS
  have BL (k : ℕ) (hk : k≤1) : iteratedDeriv k b' 0=iteratedDeriv k b 0 :=
    (iteratedDeriv_time_line I IO x B' (fun t ht=>analyticAt_of_material_tangent (HB' t ht)) k I₀).trans
      ((Bcut k hk x hx).trans
        (iteratedDeriv_time_line I IO x B (fun t ht=>analyticAt_of_material_tangent (HB t ht)) k I₀).symm)
  have NL (k : ℕ) (hk : k≤2) : iteratedDeriv k n' 0=iteratedDeriv k n 0 :=
    (iteratedDeriv_time_line I IO x (fun q=>N' q i) (fun t ht=>analyticAt_of_material_tangent (FN' i t ht)) k I₀).trans
      ((L.N i k hk x hx).trans
        (iteratedDeriv_time_line I IO x (fun q=>N q i) (fun t ht=>analyticAt_of_material_tangent (FN i t ht)) k I₀).symm)
  have Sx : b=ᶠ[𝓝 0]actualNativeTemporalBtt p (fun t=>X (t,x)) :=
    mem_of_superset (IO.mem_nhds I₀) (original_actual_pure_Btt_equals_time_slice I IO x S.F S.U S.Ui FX)
  have Sy : b'=ᶠ[𝓝 0]actualNativeTemporalBtt p (fun t=>Y (t,x)) :=
    mem_of_superset (IO.mem_nhds I₀) (original_actual_pure_Btt_equals_time_slice I IO x T.F T.U T.Ui FY)
  have CK := original_CK_fourth_jet_actual_pure_temporal_Btt p j N₀ τ X Y x I I₀ IO A A' phys base low four
  have Top : iteratedDeriv 2 b' 0-iteratedDeriv 2 b 0=Z := by
    apply Prod.ext
    · funext k
      let π : Tangent→L[ℝ]ℝ := (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ Laboratory M3)
      have S₁ : (fun t=>π (b t))=ᶠ[𝓝 0]
          (fun t=>(actualNativeTemporalBtt p (fun s=>X (s,x)) t).1 k) := Sx.fun_comp π
      have S₂ : (fun t=>π (b' t))=ᶠ[𝓝 0]
          (fun t=>(actualNativeTemporalBtt p (fun s=>Y (s,x)) t).1 k) := Sy.fun_comp π
      change π (iteratedDeriv 2 b' 0)-π (iteratedDeriv 2 b 0)=Z.1 k
      exact (congrArg₂ (·-·) ((iterations_project π AB').symm.trans (S₂.iteratedDeriv_eq 2))
        ((iterations_project π AB).symm.trans (S₁.iteratedDeriv_eq 2))).trans (CK.1 k)
    · let π : Tangent→L[ℝ]M3 := ContinuousLinearMap.snd ℝ Laboratory M3
      have S₁ : (fun t=>π (b t))=ᶠ[𝓝 0]
          (fun t=>(actualNativeTemporalBtt p (fun s=>X (s,x)) t).2) := Sx.fun_comp π
      have S₂ : (fun t=>π (b' t))=ᶠ[𝓝 0]
          (fun t=>(actualNativeTemporalBtt p (fun s=>Y (s,x)) t).2) := Sy.fun_comp π
      change π (iteratedDeriv 2 b' 0)-π (iteratedDeriv 2 b 0)=Z.2
      exact (congrArg₂ (·-·) ((iterations_project π AB').symm.trans (S₂.iteratedDeriv_eq 2))
        ((iterations_project π AB).symm.trans (S₁.iteratedDeriv_eq 2))).trans CK.2
  have D := original_actual_time_normal_second_response p.κ n n' b b' 0 Z AN AN' AB AB' NL BL Top
  have Q := material_second_time_partial_eq_slice I IO x (fun z=>S.normalTT p.κ d z i)
    (fun t ht=>native_normalTT_analytic S p.κ d (t,x) (FX t ht) i (FN i t ht)) I₀
  have Q' := material_second_time_partial_eq_slice I IO x (fun z=>T.normalTT p.κ d z i)
    (fun t ht=>native_normalTT_analytic T p.κ d (t,x) (FY t ht) i (FN' i t ht)) I₀
  exact (congrArg₂ (·-·) Q' Q).trans D

#print axioms original_CK_actual_normal_TT_time_response
end
end SAQG.Sections.Gravity.MaterialGramConnection
