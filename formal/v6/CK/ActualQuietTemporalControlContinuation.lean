import CK.QuietTemporalExactControls
import Gravity.MaterialCKSpatialAnalytic
/-! Continue the original three quiet normal columns into a measured
analytic spatial neighborhood. Their prescribed P,Q and all normal
Gram rows are maintained exactly by the actual measured matrix. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietMaterialReference SAQG.Sections.Gravity.QuietAnalyticMeridian
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 1024
attribute [local irreducible] analyticCKMatrix actualCKMap

def quietTemporalControlReadings (i : Fin 3) (c : ℝ) : FieldOffsets :=
  Fin.addCases (m:=10) (n:=3) (fun _=>0) ![if i=0 then 1 else 0,if i=1 then 1 else 0,c]

def actualContinuedQuietTemporalControl (p : ChartParameters) (j : LowerCKJet)
    (N : MaterialGramConnection.Tangent) (i : Fin 3) (c : ℝ) : FieldOffsets :=
  (analyticCKMatrix p j N)⁻¹ *ᵥ quietTemporalControlReadings i c

theorem original_actual_continued_quiet_normal_columns_read
    (p : ChartParameters) (j : LowerCKJet) (N : MaterialGramConnection.Tangent)
    (i : Fin 3) (c : ℝ) (D : (analyticCKMatrix p j N).det≠0) :
    actualCKMap p j N (actualContinuedQuietTemporalControl p j N i c)=quietTemporalControlReadings i c := by
  rw [←LinearMap.toMatrix'_mulVec,actual_CK_matrix_represents_readout,actualContinuedQuietTemporalControl,
    Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr D),Matrix.one_mulVec]

theorem original_continued_quiet_normal_columns_joint_analytic
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    (p : ChartParameters) (j : X→LowerCKJet) (N : X→MaterialGramConnection.Tangent)
    (i : Fin 3) (c : X→ℝ) (A : AnalyticCKJetAt j x) (B : AnalyticTangent N x)
    (C : AnalyticAt ℝ c x)
    (F : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (j x).point)
    (M : AnalyticAt ℝ (movingActualMark p) ((j x).point,(j x).spatialRate 2))
    (D : (analyticCKMatrix p (j x) (N x)).det≠0) :
    AnalyticAt ℝ (fun w=>actualContinuedQuietTemporalControl p (j w) (N w) i (c w)) x := by
  have J := (original_CK_actual_common_rows_joint_analytic p A B F M).nonsing_inv D
  have C' (k : Fin 13) : AnalyticAt ℝ (fun w=>quietTemporalControlReadings i (c w) k) x := by
    induction k using Fin.addCases (m:=10) (n:=3) with
    | left k => simp only [quietTemporalControlReadings,Fin.addCases_left]; exact analyticAt_const
    | right k =>
      fin_cases k
      · exact analyticAt_const
      · exact analyticAt_const
      · exact C
  apply AnalyticAt.pi
  intro k
  unfold actualContinuedQuietTemporalControl
  simp only [Matrix.mulVec,dotProduct]
  exact Finset.analyticAt_fun_sum Finset.univ fun l _=>(J k l).mul (C' l)

theorem original_continued_quiet_normal_columns_are_literal_on_the_ring
    (ref : Reference) (R : ℝ) (S0 : SourceRange ref) (hR : 0<R)
    (HT : ∀ x∈Ioo (-R) R,0<S ref.S0 x^2-ref.d^2 ∧
      0≤1-(B₁ ref.S0 ref.d x)^2-(f₁ ref.S0 ref.d x)^2)
    (A : let p:=physicalQuietParams ref ref.η
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (materialRingPoint ref.y,0))
    (M : ∀ y,AnalyticAt ℝ (movingActualMark (physicalQuietParams ref ref.η)) (equatorAngularJet y))
    (i : Fin 3) :
    let p:=physicalQuietParams ref ref.η
    let j:=actualQuietCKJet ref.y
    let N:=actualQuietCompletion ref ref.η
    let E:=quietTemporalLaunchColumns ref
    let k:=actualCKMap p j N (E i) 12
    actualContinuedQuietTemporalControl p j N i k=E i := by
  intro p j N E k
  have D := literal_quiet_reference_CK_nonsingular ref S0
  have U : Function.Injective (actualCKMap p j N) := by
    intro u v e
    apply Matrix.mulVec_injective_iff_isUnit.mpr
      ((analyticCKMatrix p j N).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr D))
    rw [←actual_CK_matrix_represents_readout,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,e]
  apply U
  rw [original_actual_continued_quiet_normal_columns_read p j N i k D]
  obtain ⟨G,P0,P1,P2⟩:=original_quiet_temporal_control_columns_all_rows ref R S0 hR HT A M
  funext a
  induction a using Fin.addCases (m:=10) (n:=3) with
  | left a =>
    rw [quietTemporalControlReadings,Fin.addCases_left]
    exact (G i a).symm
  | right a =>
    fin_cases a
    · change (if i=0 then (1:ℝ) else 0)=actualCKMap p j N (E i) 10
      fin_cases i
      · exact P0.1.symm
      · exact P1.1.symm
      · exact P2.1.symm
    · change (if i=1 then (1:ℝ) else 0)=actualCKMap p j N (E i) 11
      fin_cases i
      · exact P0.2.symm
      · exact P1.2.symm
      · exact P2.2.symm
    · rfl

#print axioms original_actual_continued_quiet_normal_columns_read
#print axioms original_continued_quiet_normal_columns_joint_analytic
#print axioms original_continued_quiet_normal_columns_are_literal_on_the_ring
end
end SAQG.Sections.Gravity.MaterialExterior
