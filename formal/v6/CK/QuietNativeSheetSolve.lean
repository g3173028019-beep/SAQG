import CK.QuietSheetMarkForce
import Gravity.MaterialCKMeasuredFreeDrive
/-! The explicit quiet zero-offset sheet solves the original spatial
z/x ordinary systems when the fixed quiet projections are extended
as their actual reference readouts on that sheet. No quiet reference
acceleration is hypothesized. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1400000

def quietFullCompletionJet (x : Spacetime) : LowerCKJet :=
  ⟨(x,0),nativeQuietDirection 1 0 0 0,
    ![nativeQuietDirection 0 1 0 0,nativeQuietDirection 0 0 1 0,nativeQuietDirection 0 0 0 1],
    fun _ _=>0,fun _=>0⟩
def quietFullCovariantOffset (p : ChartParameters) (x : Spacetime) (s : Fin 3) : FieldOffsets :=
  (decodedConnectionCorrection p (x,0) ((quietFullCompletionJet x).spatialRate s)).2

def quietFullZCompletion (p : ChartParameters) (x : Spacetime) (N : Tangent) : Fin 8→ℝ :=
  fun i=>(originalZCompleted p (quietFullCompletionJet x) N *ᵥ quietFullCovariantOffset p x 0) (Fin.natAdd 5 i)
def quietFullXCompletion (p : ChartParameters) (x : Spacetime) (N : Tangent) : Fin 5→ℝ :=
  fun i=>(originalXCompleted p (quietFullCompletionJet x) N *ᵥ quietFullCovariantOffset p x 1) (Fin.natAdd 8 i)

theorem actual_quiet_full_completion_restricts_to_ring
    (p : ChartParameters) (ref : Reference) (y : ℝ) :
    quietFullZCompletion p (materialRingPoint y) (quietPhysicalSeed ref 2 y)=quietZFreeReadings p ref y ∧
    quietFullXCompletion p (materialRingPoint y) (quietPhysicalSeed ref 2 y)=quietXFreeReadings p ref y :=
  ⟨rfl,rfl⟩

def quietFullSpatialForcing (p : ChartParameters) (x : Spacetime) (s : Fin 3) : SpatialStageForcing :=
  let j:=quietFullCompletionJet x
  let F:=movingLaboratory p
  let U:=movingU p
  let C:=movingInv p
  let d:=j.spatialRate
  let a:=d s
  ⟨scalarPartial (inducedGram p.κ F U C a a) a (x,0),
    fun i=>derivedAi p.κ F U C a (d i) (x,0),
    fun i k=>scalarPartial (derivedAi p.κ F U C a (d k)) (d i) (x,0),
    fun i k=>scalarPartial (scalarPartial (inducedGram p.κ F U C (d i) (d k)) a) a (x,0),
    quietSpatialPReference p x a.1,
    deriv (fun y : ℝ=>quietSpatialPReference p (x+y • quietAngularSpacetime) a.1) 0⟩

theorem quiet_affine_lower_spatial_is_second_form (p : ChartParameters) (x : Spacetime) (i k : Fin 3) :
    actualLowerSpatial p (quietFullCompletionJet x) i k=
      secondForm (movingLaboratory p) (movingU p) (movingInv p)
        ((quietFullCompletionJet x).spatialRate i) ((quietFullCompletionJet x).spatialRate k) (x,0) := by
  unfold actualLowerSpatial actualChartLowerSecond actualChartVelocity
  change targetVelocity (movingLaboratory p) (movingU p) (movingInv p) 0 (x,0)+_ = _
  have Z : targetVelocity (movingLaboratory p) (movingU p) (movingInv p) (0:MovingInput) (x,0)=0 := by
    apply Prod.ext
    · funext i
      change fderiv ℝ (fun q=>movingLaboratory p q i) (x,0) 0=0
      exact map_zero _
    · change movingInv p (x,0)*fderiv ℝ (movingU p) (x,0) 0=0
      rw [map_zero,Matrix.mul_zero]
  rw [Z,zero_add]
  rfl

private theorem assemble_z_spatial_rows (p : ChartParameters) (j : LowerCKJet)
    (g : SpatialStageForcing) (A : FieldOffsets)
    (a : targetPair p.κ (actualChartVelocity p j.point (offsetDirection A)) (actualChartVelocity p j.point (j.spatialRate 0))=g.ds_gss/2)
    (b : targetPair p.κ (actualChartVelocity p j.point (offsetDirection A)) (actualChartVelocity p j.point (j.spatialRate 2))=g.a 2)
    (c : 2*targetPair p.κ (actualChartVelocity p j.point (offsetDirection A)) (actualLowerSpatial p j 2 2)=spatialStageGramForcing p j g 0 2 2)
    (d : covectorP (movingActualMark p) (j.point,j.spatialRate 2) (offsetDirection A)=g.pRow)
    (e : localJetQ (movingActualMark p) j.angular (offsetDirection A)=spatialStageMarkForcing p j g 0) :
    originalZStageReadings p j A=originalZStageRhs p j g := by
  funext i;fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e

private theorem assemble_x_spatial_rows (p : ChartParameters) (j : LowerCKJet)
    (g : SpatialStageForcing) (A : FieldOffsets)
    (r₀ : targetPair p.κ (actualChartVelocity p j.point (offsetDirection A)) (actualChartVelocity p j.point (j.spatialRate 1))=g.ds_gss/2)
    (r₁ : targetPair p.κ (actualChartVelocity p j.point (offsetDirection A)) (actualChartVelocity p j.point (j.spatialRate 0))=g.a 0)
    (r₂ : targetPair p.κ (actualChartVelocity p j.point (offsetDirection A)) (actualChartVelocity p j.point (j.spatialRate 2))=g.a 2)
    (r₃ : 2*targetPair p.κ (actualChartVelocity p j.point (offsetDirection A)) (actualLowerSpatial p j 0 0)=spatialStageGramForcing p j g 1 0 0)
    (r₄ : 2*targetPair p.κ (actualChartVelocity p j.point (offsetDirection A)) (actualLowerSpatial p j 0 2)=spatialStageGramForcing p j g 1 0 2)
    (r₅ : 2*targetPair p.κ (actualChartVelocity p j.point (offsetDirection A)) (actualLowerSpatial p j 2 2)=spatialStageGramForcing p j g 1 2 2)
    (r₆ : covectorP (movingActualMark p) (j.point,j.spatialRate 2) (offsetDirection A)=g.pRow)
    (r₇ : localJetQ (movingActualMark p) j.angular (offsetDirection A)=spatialStageMarkForcing p j g 1) :
    originalXStageReadings p j A=originalXStageRhs p j g := by
  funext i;fin_cases i
  · exact r₀
  · exact r₁
  · exact r₂
  · exact r₃
  · exact r₄
  · exact r₅
  · exact r₆
  · exact r₇

private theorem actual_quiet_sheet_original_spatial_rows
    (p : ChartParameters) (x : Spacetime)
    (hκ : 0<p.κ) (ha : p.a≠0) (hab : p.a^2+p.b^2=1) (hd : 0<p.d) (hn : p.d^2=3*p.κ/2)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (x,0))
    (hM : AnalyticAt ℝ (movingActualMark p) ((x,0),equatorAngleDirection))
    (hD : (offsetDecodedMatrix p (x,0)).det≠0) :
    let j:=quietFullCompletionJet x
    let a:=quietFullCovariantOffset p x
    let g:=quietFullSpatialForcing p x
    originalZStageReadings p j (a 0)=originalZStageRhs p j (g 0) ∧
    originalXStageReadings p j (a 1)=originalXStageRhs p j (g 1) := by
  intro j a g
  let F:=movingLaboratory p
  let U:=movingU p
  let C:=movingInv p
  let B:=secondForm F U C
  let X:=targetVelocity F U C
  let d:=j.spatialRate
  have AH (s : Fin 3) : offsetDirection (a s)=decodedConnectionCorrection p (x,0) (d s) := rfl
  have BA (s : Fin 3) : actualChartVelocity p (x,0) (offsetDirection (a s))=B (d s) (d s) (x,0) := by
    rw [AH]
    exact decoded_connection_correction_exact p (x,0) (d s) hF hD
  have LG (i k : Fin 3) : actualLowerSpatial p j i k=B (d i) (d k) (x,0) :=
    quiet_affine_lower_spatial_is_second_form p x i k
  have L (s : Fin 3) : targetPair p.κ (B (d s) (d s) (x,0)) (X (d s) (x,0))=(g s).ds_gss/2 :=
    (length_and_mixed_acceleration p.κ hF (d s) (d s)).1
  have M (s i : Fin 3) : targetPair p.κ (B (d s) (d s) (x,0)) (X (d i) (x,0))=(g s).a i :=
    (length_and_mixed_acceleration p.κ hF (d s) (d i)).2
  have G (s i k : Fin 3) :
      2*targetPair p.κ (B (d s) (d s) (x,0)) (B (d i) (d k) (x,0))=
      spatialStageGramForcing p j (g s) s i k := by
    unfold spatialStageGramForcing
    rw [LG,LG]
    exact full_target_Gram_acceleration p.κ hF (d s) (d i) (d k)
  have eqZ (s : Fin 3) : spatialStageMarkJet j s=quietStageMarkLower x (d s).1 := by
    fin_cases s <;> rfl
  have QD (s : Fin 3) :
      localJetQ (movingActualMark p) j.angular (offsetDirection (a s))=spatialStageMarkForcing p j (g s) s := by
    have r := original_spatial_axis_uses_same_mark_Q p j s
    rw [eqZ] at r
    rw [←r,AH]
    unfold spatialStageMarkForcing
    rw [eqZ]
    have e : d s=((d s).1,0) := by fin_cases s <;> rfl
    have S := actual_quiet_sheet_satisfies_true_spatial_Q_remainder p x (d s).1 hκ ha hab hd hn hF hM hD
    rw [←e] at S
    have Gs : (g s).pRowY=deriv (fun u : ℝ=>quietSpatialPReference p (x+u • quietAngularSpacetime) (d s).1) 0 := rfl
    rw [Gs]; exact S
  have P (s : Fin 3) : covectorP (movingActualMark p) ((x,0),d 2) (offsetDirection (a s))=(g s).pRow := by
    fin_cases s <;> rfl
  have Z : originalZStageReadings p j (a 0)=originalZStageRhs p j (g 0) := by
    apply assemble_z_spatial_rows p j (g 0) (a 0)
    · rw [show j.point=(x,0) from rfl,BA];exact L 0
    · rw [show j.point=(x,0) from rfl,BA];exact M 0 2
    · rw [show j.point=(x,0) from rfl,BA,LG];exact G 0 2 2
    · exact P 0
    · exact QD 0
  have K : originalXStageReadings p j (a 1)=originalXStageRhs p j (g 1) := by
    apply assemble_x_spatial_rows p j (g 1) (a 1)
    · rw [show j.point=(x,0) from rfl,BA];exact L 1
    · rw [show j.point=(x,0) from rfl,BA];exact M 1 0
    · rw [show j.point=(x,0) from rfl,BA];exact M 1 2
    · rw [show j.point=(x,0) from rfl,BA,LG];exact G 1 0 0
    · rw [show j.point=(x,0) from rfl,BA,LG];exact G 1 0 2
    · rw [show j.point=(x,0) from rfl,BA,LG];exact G 1 2 2
    · exact P 1
    · exact QD 1
  exact ⟨Z,K⟩

theorem actual_quiet_sheet_solves_original_spatial_ordinary_equations
    (p : ChartParameters) (x : Spacetime) (N : Tangent)
    (hκ : 0<p.κ) (ha : p.a≠0) (hab : p.a^2+p.b^2=1) (hd : 0<p.d) (hn : p.d^2=3*p.κ/2)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (x,0))
    (hM : AnalyticAt ℝ (movingActualMark p) ((x,0),equatorAngleDirection))
    (hD : (offsetDecodedMatrix p (x,0)).det≠0)
    (hRank : (analyticCKMatrix p (quietFullCompletionJet x) N).det≠0) :
    let j:=quietFullCompletionJet x
    spatialStageOrdinaryAcceleration p j 0
      (zStageCovariantCoordinates p j (quietFullSpatialForcing p x 0) N (quietFullZCompletion p x N))=0 ∧
    spatialStageOrdinaryAcceleration p j 1
      (xStageCovariantCoordinates p j (quietFullSpatialForcing p x 1) N (quietFullXCompletion p x N))=0 := by
  intro j
  let a:=quietFullCovariantOffset p x
  let g:=quietFullSpatialForcing p x
  have AH (s : Fin 3) : offsetDirection (a s)=decodedConnectionCorrection p (x,0) (j.spatialRate s) := rfl
  obtain ⟨Z,K⟩:=actual_quiet_sheet_original_spatial_rows p x hκ ha hab hd hn hF hM hD
  have Hdet:=original_spatial_stage_completions_nonsingular p j N hRank
  have eZ : originalZCompleted p j N *ᵥ a 0=
      Fin.addCases (m:=5) (n:=8) (originalZStageRhs p j (g 0)) (quietFullZCompletion p x N) := by
    funext i
    induction i using Fin.addCases (m:=5) (n:=8) with
    | left k => rw [Fin.addCases_left,original_Z_completed_has_genuine_stage_rows,Z]
    | right k => rw [Fin.addCases_right];rfl
  have eX : originalXCompleted p j N *ᵥ a 1=
      Fin.addCases (m:=8) (n:=5) (originalXStageRhs p j (g 1)) (quietFullXCompletion p x N) := by
    funext i
    induction i using Fin.addCases (m:=8) (n:=5) with
    | left k => rw [Fin.addCases_left,original_X_completed_has_genuine_stage_rows,K]
    | right k => rw [Fin.addCases_right];rfl
  have zSolve : zStageCovariantCoordinates p j (g 0) N (quietFullZCompletion p x N)=a 0 := by
    unfold zStageCovariantCoordinates;rw [←eZ,Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr Hdet.1),Matrix.one_mulVec]
  have xSolve : xStageCovariantCoordinates p j (g 1) N (quietFullXCompletion p x N)=a 1 := by
    unfold xStageCovariantCoordinates;rw [←eX,Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr Hdet.2),Matrix.one_mulVec]
  constructor
  · rw [zSolve];unfold spatialStageOrdinaryAcceleration;rw [show j.point=(x,0) from rfl,AH,sub_self]
  · rw [xSolve];unfold spatialStageOrdinaryAcceleration;rw [show j.point=(x,0) from rfl,AH,sub_self]

#print axioms actual_quiet_full_completion_restricts_to_ring
#print axioms actual_quiet_sheet_solves_original_spatial_ordinary_equations
end
end SAQG.Sections.Gravity.MaterialGramConnection
