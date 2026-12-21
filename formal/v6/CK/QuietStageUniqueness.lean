import CK.QuietNativeSheetSolve
import CK.ActualUniformStages
/-! The literal δ=0 zero-offset quiet profiles are actual z/x Cauchy
histories; native CK uniqueness identifies any admissible analytic
constructed branch with them when the launch traces agree.
All second derivatives then agree by equality of analytic germs. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.MaterialGramConnection SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1200000

def quietZProfile : TX StageSpace→L[ℝ]MovingInput where
  toFun q:=((q.2.2.1,q.2.1,q.1,q.2.2.2),0)
  map_add' _ _:=by simp [Prod.add_def]
  map_smul' _ _:=by simp [Prod.smul_def]
def quietXProfile : TX StageSpace→L[ℝ]MovingInput where
  toFun q:=((q.2.1,q.1,q.2.2.1,q.2.2.2),0)
  map_add' _ _:=by simp [Prod.add_def]
  map_smul' _ _:=by simp [Prod.smul_def]

def zReferenceR (q : TX StageSpace) : LowerCKJet := quietFullCompletionJet (quietZProfile q).1
def xReferenceR (q : TX StageSpace) : LowerCKJet := quietFullCompletionJet (quietXProfile q).1
def zReferenceG (p : ChartParameters) (q : TX StageSpace) : SpatialStageForcing :=
  quietFullSpatialForcing p (quietZProfile q).1 0
def xReferenceG (p : ChartParameters) (q : TX StageSpace) : SpatialStageForcing :=
  quietFullSpatialForcing p (quietXProfile q).1 1
def zReferenceFree (p : ChartParameters) (N : TX StageSpace→Tangent) (q : TX StageSpace) : Fin 8→ℝ :=
  quietFullZCompletion p (quietZProfile q).1 (N q)
def xReferenceFree (p : ChartParameters) (N : TX StageSpace→Tangent) (q : TX StageSpace) : Fin 5→ℝ :=
  quietFullXCompletion p (quietXProfile q).1 (N q)

private theorem clm_first_constant (L : TX StageSpace→L[ℝ]MovingInput) (u : TX StageSpace) :
    readPartial L u=fun _=>L u := by
  funext q;unfold readPartial;rw [L.fderiv]

private theorem clm_second_zero (L : TX StageSpace→L[ℝ]MovingInput) (u v : TX StageSpace) (q : TX StageSpace) :
    readPartial (readPartial L u) v q=0 := by
  rw [clm_first_constant]
  unfold readPartial
  rw [fderiv_const_apply]
  rfl

theorem actual_quiet_z_profile_packs_literal_lower_jet (q : TX StageSpace) :
    packZCauchyKnown (zReferenceR q) (earlyZActualLower yStage quietZProfile q)=zReferenceR q := by
  unfold zReferenceR packZCauchyKnown earlyZActualLower
  dsimp only
  simp only [clm_second_zero]
  simp only [clm_first_constant]
  unfold quietFullCompletionJet
  congr 1
  all_goals first | rfl | (funext i k;fin_cases i <;> fin_cases k <;> rfl)

theorem actual_quiet_x_profile_packs_literal_lower_jet (q : TX StageSpace) :
    packXCauchyKnown (xReferenceR q) (earlyXActualLower (0,1,0) yStage quietXProfile q)=xReferenceR q := by
  unfold xReferenceR packXCauchyKnown earlyXActualLower
  dsimp only
  simp only [clm_second_zero]
  simp only [clm_first_constant]
  unfold quietFullCompletionJet
  congr 1
  all_goals first | rfl | (funext i k;fin_cases i <;> fin_cases k <;> rfl)

structure QuietEarlyRegular (p : ChartParameters) (x : Spacetime) (N : Tangent) : Prop where
  field : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (x,0)
  mark : AnalyticAt ℝ (movingActualMark p) ((x,0),equatorAngleDirection)
  decoder : (offsetDecodedMatrix p (x,0)).det≠0
  rank : (analyticCKMatrix p (quietFullCompletionJet x) N).det≠0

theorem actual_quiet_z_profile_solves_original_rhs (p : ChartParameters) (N : TX StageSpace→Tangent)
    (hκ : 0<p.κ) (ha : p.a≠0) (hab : p.a^2+p.b^2=1) (hd : 0<p.d) (hn : p.d^2=3*p.κ/2)
    (q : TX StageSpace) (R : QuietEarlyRegular p (quietZProfile q).1 (N q)) :
    CKSecondOrderAt (fun _ : Unit=>yStage) (originalZStageFirstRhs p zReferenceR (zReferenceG p) N (zReferenceFree p N))
      quietZProfile q := by
  change readPartial (readPartial quietZProfile evolutionAxis) evolutionAxis q=
    originalZOrdinaryLowerOnly p (zReferenceR q) (earlyZActualLower yStage quietZProfile q) (zReferenceG p q) (N q) (zReferenceFree p N q)
  unfold originalZOrdinaryLowerOnly
  rw [actual_quiet_z_profile_packs_literal_lower_jet,clm_second_zero]
  exact (actual_quiet_sheet_solves_original_spatial_ordinary_equations p (quietZProfile q).1 (N q) hκ ha hab hd hn
    R.field R.mark R.decoder R.rank).1.symm

theorem actual_quiet_x_profile_solves_original_rhs (p : ChartParameters) (N : TX StageSpace→Tangent)
    (hκ : 0<p.κ) (ha : p.a≠0) (hab : p.a^2+p.b^2=1) (hd : 0<p.d) (hn : p.d^2=3*p.κ/2)
    (q : TX StageSpace) (R : QuietEarlyRegular p (quietXProfile q).1 (N q)) :
    CKSecondOrderAt radialStages (originalXStageFirstRhs p xReferenceR (xReferenceG p) N (xReferenceFree p N))
      quietXProfile q := by
  change readPartial (readPartial quietXProfile evolutionAxis) evolutionAxis q=
    originalXOrdinaryLowerOnly p (xReferenceR q) (earlyXActualLower (0,1,0) yStage quietXProfile q) (xReferenceG p q) (N q) (xReferenceFree p N q)
  unfold originalXOrdinaryLowerOnly
  rw [actual_quiet_x_profile_packs_literal_lower_jet,clm_second_zero]
  exact (actual_quiet_sheet_solves_original_spatial_ordinary_equations p (quietXProfile q).1 (N q) hκ ha hab hd hn
    R.field R.mark R.decoder R.rank).2.symm

theorem actual_delta_zero_z_CK_has_literal_quiet_jets (p : ChartParameters) (N : TX StageSpace→Tangent)
    (hκ : 0<p.κ) (ha : p.a≠0) (hab : p.a^2+p.b^2=1) (hd : 0<p.d) (hn : p.d^2=3*p.κ/2)
    (x : StageSpace) (F : TX StageSpace→MovingInput)
    (A : AnalyticAt ℝ F (0,x))
    (J : let K:=originalZStageFirstRhs p zReferenceR (zReferenceG p) N (zReferenceFree p N)
      AnalyticAt ℝ (flatRhs K) (readArgs (fun _ : Unit=>yStage) (state (physExt (fun _ : Unit=>yStage) F) (0,x))))
    (R : ∀ᶠ q in 𝓝 ((0:ℝ),x),QuietEarlyRegular p (quietZProfile q).1 (N q))
    (P : ∀ᶠ q in 𝓝 ((0:ℝ),x),CKSecondOrderAt (fun _ : Unit=>yStage)
      (originalZStageFirstRhs p zReferenceR (zReferenceG p) N (zReferenceFree p N)) F q)
    (D : (fun y=>F (0,y))=ᶠ[𝓝 x] fun y=>quietZProfile (0,y))
    (V : (fun y=>readPartial F evolutionAxis (0,y))=ᶠ[𝓝 x] fun y=>readPartial quietZProfile evolutionAxis (0,y)) :
    F=ᶠ[𝓝 ((0:ℝ),x)] quietZProfile :=
  original_second_order_CK_unique (fun _ : Unit=>yStage)
    (originalZStageFirstRhs p zReferenceR (zReferenceG p) N (zReferenceFree p N))
    A (quietZProfile.analyticAt _) J (P.and (R.mono (fun q h=>actual_quiet_z_profile_solves_original_rhs p N hκ ha hab hd hn q h))) D V

theorem actual_delta_zero_x_CK_has_literal_quiet_jets (p : ChartParameters) (N : TX StageSpace→Tangent)
    (hκ : 0<p.κ) (ha : p.a≠0) (hab : p.a^2+p.b^2=1) (hd : 0<p.d) (hn : p.d^2=3*p.κ/2)
    (x : StageSpace) (F : TX StageSpace→MovingInput)
    (A : AnalyticAt ℝ F (0,x))
    (J : let K:=originalXStageFirstRhs p xReferenceR (xReferenceG p) N (xReferenceFree p N)
      AnalyticAt ℝ (flatRhs K) (readArgs radialStages (state (physExt radialStages F) (0,x))))
    (R : ∀ᶠ q in 𝓝 ((0:ℝ),x),QuietEarlyRegular p (quietXProfile q).1 (N q))
    (P : ∀ᶠ q in 𝓝 ((0:ℝ),x),CKSecondOrderAt radialStages
      (originalXStageFirstRhs p xReferenceR (xReferenceG p) N (xReferenceFree p N)) F q)
    (D : (fun y=>F (0,y))=ᶠ[𝓝 x] fun y=>quietXProfile (0,y))
    (V : (fun y=>readPartial F evolutionAxis (0,y))=ᶠ[𝓝 x] fun y=>readPartial quietXProfile evolutionAxis (0,y)) :
    F=ᶠ[𝓝 ((0:ℝ),x)] quietXProfile :=
  original_second_order_CK_unique radialStages
    (originalXStageFirstRhs p xReferenceR (xReferenceG p) N (xReferenceFree p N))
    A (quietXProfile.analyticAt _) J (P.and (R.mono (fun q h=>actual_quiet_x_profile_solves_original_rhs p N hκ ha hab hd hn q h))) D V

#print axioms actual_quiet_z_profile_packs_literal_lower_jet
#print axioms actual_quiet_x_profile_packs_literal_lower_jet
#print axioms actual_quiet_z_profile_solves_original_rhs
#print axioms actual_quiet_x_profile_solves_original_rhs
#print axioms actual_delta_zero_z_CK_has_literal_quiet_jets
#print axioms actual_delta_zero_x_CK_has_literal_quiet_jets
end
end SAQG.Sections.Gravity.MaterialExterior
