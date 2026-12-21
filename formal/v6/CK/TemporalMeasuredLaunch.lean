import CK.ActualRegisteredCauchySplice
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
/-! The temporal launch is the actual measured CK table with the first
(time-length) row made quadratic. The velocity differential is the
exact measured table with that row doubled, not a new rank assumption. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 1024

private theorem chart_offset_tangent (p : ChartParameters) (q : MovingInput) (v : FieldOffsets) :
    actualChartVelocity p q (offsetDirection v)=offsetTangentLinear p q v := rfl

attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark targetPair actualChartVelocity actualChartLowerSecond

private def launchGramLinear (p : ChartParameters) (q : MovingInput) :
    FieldOffsets→ₗ[ℝ]FieldOffsets→ₗ[ℝ]ℝ where
  toFun a:=(targetLowering p.κ (offsetTangentLinear p q a)).comp (offsetTangentLinear p q)
  map_add' a b := by
    apply LinearMap.ext; intro w
    change targetPair p.κ (offsetTangentLinear p q w) (offsetTangentLinear p q (a+b))=_
    rw [map_add,targetPair_add_right]
    rfl
  map_smul' a b := by
    apply LinearMap.ext; intro w
    change targetPair p.κ (offsetTangentLinear p q w) (offsetTangentLinear p q (a • b))=_
    rw [map_smul, targetPair_symm p.κ (offsetTangentLinear p q w) (a • (offsetTangentLinear p q b))]
    change targetLowering p.κ (offsetTangentLinear p q w) (a • offsetTangentLinear p q b)=_
    rw [map_smul]
    change a • targetPair p.κ (offsetTangentLinear p q b) (offsetTangentLinear p q w)=
      a • targetPair p.κ (offsetTangentLinear p q w) (offsetTangentLinear p q b)
    rw [targetPair_symm]

private def launchGramCLM (p : ChartParameters) (q : MovingInput) :
    FieldOffsets→L[ℝ]FieldOffsets→L[ℝ]ℝ :=
  (launchGramLinear p q).toContinuousBilinearMap

def actualLaunchTimeGram (p : ChartParameters) (q : MovingInput) (a : FieldOffsets) : ℝ :=
  launchGramCLM p q a a

def literalTemporalLaunchRows (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (v : FieldOffsets) : FieldOffsets :=
  Function.update (actualCKMap p j N v) 0 (actualLaunchTimeGram p j.point v)

private def launchRowScale (i : Fin 13) : ℝ := if i=0 then 2 else 1

def launchRowsAtVelocity (_p : ChartParameters) (j : LowerCKJet) (v : FieldOffsets) : LowerCKJet :=
  {j with sRate:=offsetDirection v}

def literalTemporalLaunchDiffMat (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (v : FieldOffsets) :
    Matrix (Fin 13) (Fin 13) ℝ :=
  Matrix.diagonal launchRowScale * analyticCKMatrix p (launchRowsAtVelocity p j v) N

theorem launchCKMap_other_rows
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (v w : FieldOffsets) (i : Fin 13)
    (I : i≠0) :
    actualCKMap p (launchRowsAtVelocity p j v) N w i=actualCKMap p j N w i := by
  let k:=launchRowsAtVelocity p j v
  have S (a b : Fin 3) : actualLowerSpatial p (launchRowsAtVelocity p j v) a b=actualLowerSpatial p j a b := rfl
  have Q : localJetQ (movingActualMark p) k.angular=localJetQ (movingActualMark p) j.angular := rfl
  rw [actual_CK_map_entries,actual_CK_map_entries]
  induction i using Fin.addCases (m:=10) (n:=3) with
  | left i =>
    simp only [Fin.addCases_left,lowerGramLeft]
    induction i using Fin.addCases (m:=4) (n:=6) with
    | left i =>
      simp only [Fin.addCases_left]
      cases i using Fin.cases with
      | zero => exact (I rfl).elim
      | succ i => rfl
    | right i =>
      rw [Fin.addCases_right,Fin.addCases_right,S]
      rfl
  | right i =>
    rw [Fin.addCases_right,Fin.addCases_right]
    change ![_,localJetQ (movingActualMark p) k.angular (offsetDirection w),_] i=_
    rw [Q]
    rfl

theorem launchCKMap_first_row
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (v w : FieldOffsets) :
    actualCKMap p (launchRowsAtVelocity p j v) N w 0=
      targetPair p.κ (offsetTangentLinear p j.point w) (offsetTangentLinear p j.point v) := by
  rw [actual_CK_map_entries]
  change targetPair p.κ (actualChartVelocity p j.point (offsetDirection w))
    (actualChartVelocity p j.point (offsetDirection v))=_
  rw [chart_offset_tangent,chart_offset_tangent]

theorem original_temporal_launch_has_actual_velocity_differential
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (v : FieldOffsets) :
    HasFDerivAt (literalTemporalLaunchRows p j N) (literalTemporalLaunchDiffMat p j N v).mulVecLin.toContinuousLinearMap v := by
  apply hasFDerivAt_pi'.2
  intro i
  have H : ∀ w,(literalTemporalLaunchDiffMat p j N v).mulVecLin w i=
      launchRowScale i * actualCKMap p (launchRowsAtVelocity p j v) N w i := by
    intro w
    change ((Matrix.diagonal launchRowScale * analyticCKMatrix p (launchRowsAtVelocity p j v) N) *ᵥ w) i=_
    rw [←Matrix.mulVec_mulVec,Matrix.mulVec_diagonal,←actual_CK_matrix_represents_readout,LinearMap.toMatrix'_mulVec]
  by_cases I : i=0
  · subst i
    have F:=((launchGramCLM p j.point).hasFDerivAt (x:=v)).clm_apply (hasFDerivAt_id v)
    have D : (fun z=>literalTemporalLaunchRows p j N z 0)=fun z=>actualLaunchTimeGram p j.point z := by
      funext z;simp [literalTemporalLaunchRows]
    rw [D]
    refine F.congr_fderiv ?_
    next =>
      apply ContinuousLinearMap.ext; intro w
      symm
      change (literalTemporalLaunchDiffMat p j N v).mulVecLin w 0=_
      rw [H]
      change (if (0:Fin 13)=0 then (2:ℝ) else 1)*actualCKMap p (launchRowsAtVelocity p j v) N w 0=
        launchGramCLM p j.point v w+launchGramCLM p j.point w v
      have hscale : (if (0:Fin 13)=0 then (2:ℝ) else 1)=2 := by simp
      rw [hscale,launchCKMap_first_row]
      change _=targetPair p.κ (offsetTangentLinear p j.point w) (offsetTangentLinear p j.point v)+
        targetPair p.κ (offsetTangentLinear p j.point v) (offsetTangentLinear p j.point w)
      rw [targetPair_symm p.κ (offsetTangentLinear p j.point v) (offsetTangentLinear p j.point w)]
      ring
  · have D : (fun z=>literalTemporalLaunchRows p j N z i)=actualCKRow p j N i := by
      funext z;simp [literalTemporalLaunchRows,Function.update_of_ne I,actualCKMap]
    rw [D]
    refine (actualCKRow p j N i).toContinuousLinearMap.hasFDerivAt (x:=v) |>.congr_fderiv ?_
    next =>
      apply ContinuousLinearMap.ext; intro w
      symm
      change (literalTemporalLaunchDiffMat p j N v).mulVecLin w i=_
      rw [H,launchCKMap_other_rows p j N v w i I]
      simp [launchRowScale,I,actualCKMap]

theorem original_temporal_launch_exact_rank
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (v : FieldOffsets)
    (D : (analyticCKMatrix p (launchRowsAtVelocity p j v) N).det≠0) :
    (literalTemporalLaunchDiffMat p j N v).det≠0 := by
  unfold literalTemporalLaunchDiffMat
  rw [Matrix.det_mul,Matrix.det_diagonal]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) D
  intro i hi
  unfold launchRowScale
  split <;> norm_num

#print axioms original_temporal_launch_has_actual_velocity_differential
#print axioms original_temporal_launch_exact_rank
end
end SAQG.Sections.Gravity.MaterialExterior
