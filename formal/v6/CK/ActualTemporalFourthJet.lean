import CK.QuadraticDriveJets
import CK.ActualTemporalQuadraticControls
/-! Actual order-four quiet-time response to the two physical quadratic
acceleration controls. Same ordinary Cauchy position/velocity through
the temporal slice, no lower jets are changed, and the changed fourth
rate is the exact finite measured solution (P,0,W) on the active branch. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open Filter Set Matrix
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

abbrev TemporalState := ExtState StageSpace MovingInput (Fin 3)
abbrev TemporalExt := Ext MovingInput (Fin 3)

def temporalQuadraticForcing (g : TX StageSpace→CKForcing) (τ : ℝ×ℝ) (q : TX StageSpace) : CKForcing :=
  actualTemporalAddControls (g q) (q.1^2/2) τ

def actualTemporalStateLower (s : TemporalState) : LowerCKJet :=
  temporalArgsLower (readArgs temporalStages s)

def actualTemporalHistoryLower (V : TX StageSpace→MovingInput) (q : TX StageSpace) : LowerCKJet :=
  actualTemporalStateLower (state (physExt temporalStages V) q)

theorem actual_temporal_history_lower_is_analytic (V : TX StageSpace→MovingInput) {q : TX StageSpace}
    (H : AnalyticAt ℝ V q) : AnalyticCKJetAt (actualTemporalHistoryLower V) q := by
  let A := fun q=>readArgs temporalStages (state (physExt temporalStages V) q)
  have S : AnalyticAt ℝ A q :=
    (rhs_arguments_analytic temporalStages (state (physExt temporalStages V) q)).comp
      (state_analytic (physical_enlarged_analytic temporalStages H))
  have J:=actual_temporal_argument_lower_jet_is_analytic (A q)
  exact ⟨
    AnalyticAt.comp (f:=A) J.point S,AnalyticAt.comp (f:=A) J.sRate S,
    fun i=>AnalyticAt.comp (f:=A) (J.space i) S,
    fun i k=>AnalyticAt.comp (f:=A) (J.space2 i k) S,
    fun i=>AnalyticAt.comp (f:=A) (J.mixed i) S⟩

theorem actual_temporal_enlarged_rhs_control_identity
    (p : ChartParameters) (g : TX StageSpace→CKForcing) (N : TX StageSpace→Tangent)
    (τ : ℝ×ℝ) (s : TemporalState) :
    sysRhs temporalStages (actualTemporalCkRhs p (temporalQuadraticForcing g τ) N) s =
      sysRhs temporalStages (actualTemporalCkRhs p g N) s+
       (s.1.1^2/2) • ((0:MovingInput),
         actualTemporalControlRate p (actualTemporalStateLower s) (N s.1) τ,(0:Fin 3→MovingInput)) := by
  apply Prod.ext
  · change s.2.1.2.1=s.2.1.2.1+(s.1.1^2/2) • (0:MovingInput)
    rw [smul_zero,add_zero]
  · apply Prod.ext
    · change solvedOrdinaryCK p (actualTemporalStateLower s)
        (actualTemporalAddControls (g s.1) (s.1.1^2/2) τ) (N s.1)=_
      exact actual_temporal_ordinary_solver_has_exact_control_increment p _ _ _ _ _
    · change _ = _+(s.1.1^2/2) • (0:Fin 3→MovingInput)
      rw [smul_zero,add_zero]
      rfl

private theorem map_normal_jet {D A : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (n : ℕ) (L : D→L[ℝ] A) (f : TX StageSpace→D) (q : TX StageSpace)
    (H : ContDiffAt ℝ n f q) :
    jet eₜ n (L ∘ f) q=L (jet eₜ n f q) := by
  have R := L.iteratedFDeriv_comp_left H le_rfl
  exact congrArg (fun M : TX StageSpace [×n]→L[ℝ] A=>M fun _=>eₜ) R

structure TemporalControlRegular (p : ChartParameters) (N : TX StageSpace→Tangent)
    (V : TX StageSpace→MovingInput) (q : TX StageSpace) : Prop where
  normal : AnalyticTangent N q
  field : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (V q)
  mark : AnalyticAt ℝ (movingActualMark p)
    ((actualTemporalHistoryLower V q).point,(actualTemporalHistoryLower V q).spatialRate 2)
  rank : (analyticCKMatrix p (actualTemporalHistoryLower V q) (N q)).det≠0

theorem original_actual_temporal_quadratic_controls_fourth_jet
    (p : ChartParameters) (g : TX StageSpace→CKForcing) (N : TX StageSpace→Tangent)
    (τ : ℝ×ℝ) (I : Set ℝ) (S : Set StageSpace) (I₀ : 0∈I) (IO : IsOpen I) (SO : IsOpen S)
    (X Y : TX StageSpace→MovingInput)
    (AX : AnalyticOnNhd ℝ X (I×ˢ S)) (AY : AnalyticOnNhd ℝ Y (I×ˢ S))
    (XE : ∀ q∈I×ˢ S,CKSecondOrderAt temporalStages (actualTemporalCkRhs p g N) X q)
    (YE : ∀ q∈I×ˢ S,CKSecondOrderAt temporalStages (actualTemporalCkRhs p (temporalQuadraticForcing g τ) N) Y q)
    (R : ∀ q∈I×ˢ S,TemporalControlRegular p N Y q)
    (FA : ∀ x∈S,AnalyticAt ℝ (flatRhs (actualTemporalCkRhs p g N))
      (readArgs temporalStages (state (physExt temporalStages X) (0,x))))
    (C : ∀ x∈S,X (0,x)=Y (0,x))
    (V : ∀ x∈S,readPartial X evolutionAxis (0,x)=readPartial Y evolutionAxis (0,x)) :
    (∀ n≤3,∀ x∈S,jet eₜ n Y (0,x)=jet eₜ n X (0,x)) ∧
    ∀ x∈S,jet eₜ 4 Y (0,x)=jet eₜ 4 X (0,x)+
      actualTemporalControlRate p (actualTemporalHistoryLower Y (0,x)) (N (0,x)) τ := by
  let U:=physExt temporalStages X
  let W:=physExt temporalStages Y
  let H : TX StageSpace→TemporalExt:=fun q=>(0,actualTemporalControlRate p (actualTemporalHistoryLower Y q) (N q) τ,0)
  let F := sysRhs temporalStages (actualTemporalCkRhs p g N)
  have UA : AnalyticOnNhd ℝ U (I×ˢ S) := fun q h=>physical_enlarged_analytic temporalStages (AX q h)
  have WA : AnalyticOnNhd ℝ W (I×ˢ S) := fun q h=>physical_enlarged_analytic temporalStages (AY q h)
  have HA : AnalyticOnNhd ℝ H (I×ˢ S) := by
    intro q h
    have r:=R q h
    have A := actual_temporal_control_coefficients_are_analytic p τ
      (actual_temporal_history_lower_is_analytic Y (AY q h)) r.normal r.field r.mark r.rank
    exact analyticAt_const.prod (A.prod analyticAt_const)
  have UF (x) (hx : x∈S) : AnalyticAt ℝ F (state U (0,x)) :=
    system_rhs_analytic temporalStages _ _ (FA x hx)
  have Eq (K : CKLowerRhs StageSpace MovingInput (Fin 3)) (T : TX StageSpace→MovingInput)
      (q : TX StageSpace) (AT : AnalyticAt ℝ T q) (TK : CKSecondOrderAt temporalStages K T q) :
      timeDeriv (physExt temporalStages T) q=sysRhs temporalStages K (state (physExt temporalStages T) q) :=
    (enlarged_satisfies_original_iff temporalStages K AT
      (original_ck_partial_analytic AT _) (fun _=>original_ck_partial_analytic AT _)).mpr
      (original_ck_second_to_first temporalStages K AT TK)
  have EU : Set.EqOn (timeDeriv U) (F∘state U) (I×ˢ S) := fun q h=>Eq _ _ q (AX q h) (XE q h)
  have EW : Set.EqOn (timeDeriv W) (fun q=>F (state W q)+quadraticNormalDrive H q) (I×ˢ S) := by
    intro q h
    exact (Eq _ _ q (AY q h) (YE q h)).trans (actual_temporal_enlarged_rhs_control_identity p g N τ (state W q))
  have IW (x) (hx : x∈S) : U (0,x)=W (0,x) := by
    have Js : (fun y=>X (0,y))=ᶠ[𝓝 x]fun y=>Y (0,y) :=
      mem_of_superset (SO.mem_nhds hx) C
    let L : StageSpace→L[ℝ]TX StageSpace:=ContinuousLinearMap.inr ℝ ℝ StageSpace
    have DX := ((AX (0,x) ⟨I₀,hx⟩).differentiableAt.hasFDerivAt.comp x L.hasFDerivAt).fderiv
    have DY := ((AY (0,x) ⟨I₀,hx⟩).differentiableAt.hasFDerivAt.comp x L.hasFDerivAt).fderiv
    have J := Js.fderiv_eq (𝕜:=ℝ)
    have J' : (fderiv ℝ X (0,x)).comp L=(fderiv ℝ Y (0,x)).comp L := DX.symm.trans (J.trans DY)
    exact Prod.ext (C x hx) (Prod.ext (V x hx) (funext fun i=>
      congrArg (fun D : StageSpace→L[ℝ]MovingInput=>D (temporalStages i)) J'))
  obtain ⟨B,B3⟩:=actual_quadratic_drive_third_normal_jet I S I₀ IO SO F H U W UA WA HA UF EU EW IW
  let Lx : TemporalExt→L[ℝ]MovingInput:=ContinuousLinearMap.fst ℝ MovingInput (MovingInput×(Fin 3→MovingInput))
  let Lv : TemporalExt→L[ℝ]MovingInput:=(ContinuousLinearMap.fst ℝ MovingInput (Fin 3→MovingInput)).comp
    (ContinuousLinearMap.snd ℝ MovingInput (MovingInput×(Fin 3→MovingInput)))
  have Px (n) (x) (hx : x∈S) :
      jet eₜ n X (0,x)=Lx (jet eₜ n U (0,x)) ∧ jet eₜ n Y (0,x)=Lx (jet eₜ n W (0,x)) :=
    ⟨map_normal_jet n Lx U _ (UA _ ⟨I₀,hx⟩).contDiffAt,
    map_normal_jet n Lx W _ (WA _ ⟨I₀,hx⟩).contDiffAt⟩
  have Py (x) (hx : x∈S) :
      jet eₜ 4 X (0,x)=Lv (jet eₜ 3 U (0,x)) ∧ jet eₜ 4 Y (0,x)=Lv (jet eₜ 3 W (0,x)) := by
    have EX := map_normal_jet 3 Lv U (0,x) (UA _ ⟨I₀,hx⟩).contDiffAt
    have EY := map_normal_jet 3 Lv W (0,x) (WA _ ⟨I₀,hx⟩).contDiffAt
    change jet eₜ 3 (timeDeriv X) (0,x)=_ at EX
    change jet eₜ 3 (timeDeriv Y) (0,x)=_ at EY
    rw [show jet eₜ 3 (timeDeriv X) (0,x)=jet eₜ 4 X (0,x) from jet_fderiv_time _ _ (AX _ ⟨I₀,hx⟩).contDiffAt] at EX
    rw [show jet eₜ 3 (timeDeriv Y) (0,x)=jet eₜ 4 Y (0,x) from jet_fderiv_time _ _ (AY _ ⟨I₀,hx⟩).contDiffAt] at EY
    exact ⟨EX,EY⟩
  refine ⟨?_,?_⟩
  · intro n hn x hx
    rw [(Px n x hx).1,(Px n x hx).2]
    by_cases K : n≤2
    · rw [B n K x hx]
    · have e : n=3 := by omega
      rw [e,B3 x hx,map_add]
      exact add_zero _
  · intro x hx
    rw [(Py x hx).1,(Py x hx).2,B3 x hx,map_add]
    rfl

#print axioms actual_temporal_history_lower_is_analytic
#print axioms actual_temporal_enlarged_rhs_control_identity
#print axioms original_actual_temporal_quadratic_controls_fourth_jet
end
end SAQG.Sections.Gravity.MaterialExterior
