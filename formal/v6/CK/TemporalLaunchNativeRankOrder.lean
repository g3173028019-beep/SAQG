import CK.TemporalLaunchRankOpen
/-! The source's measured launch and the native temporal PDE have
different names for the first two tangential slots. Their actual
measured matrices are related by a row permutation, with torsion-free
symmetry at the exchanged mixed xz contraction. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 300
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark actualLowerSpatial actualChartVelocity targetPair

def temporalNativeTangentialSwap : Equiv.Perm (Fin 3) := Equiv.swap 0 1

def temporalNativeSwapLower (j : LowerCKJet) : LowerCKJet :=
  ⟨j.point,j.sRate,fun i => j.spatialRate (temporalNativeTangentialSwap i),
    fun i k => j.spatialSecond (temporalNativeTangentialSwap i) (temporalNativeTangentialSwap k),
    fun i => j.mixedSecond (temporalNativeTangentialSwap i)⟩

def temporalNativeRowPerm : Equiv.Perm (Fin 13) :=
  (Equiv.swap 1 2).trans ((Equiv.swap 4 6).trans (Equiv.swap 7 8))

theorem original_analytic_incoming_temporal_ordinary_second_symm
    (prior : JointLift→MovingInput) (x : JointTransverse)
    (H : AnalyticAt ℝ prior (incomingParameterSlice tOriginalOrder x)) (i j : Fin 3) :
    (actualIncomingTemporalLaunchJet prior measuredTemporalDirs x).spatialSecond i j =
      (actualIncomingTemporalLaunchJet prior measuredTemporalDirs x).spatialSecond j i := by
  let X := actualIncomingPosition tOriginalOrder prior
  have A : AnalyticAt ℝ X x := actual_incoming_joint_position_is_analytic _ _ _ H
  have D (u v : JointTransverse) : fderiv ℝ (fun z=>fderiv ℝ X z v) x u =
      fderiv ℝ (fderiv ℝ X) x u v := by
    let L : (JointTransverse→L[ℝ]MovingInput)→L[ℝ]MovingInput :=
      ContinuousLinearMap.apply ℝ MovingInput v
    exact congrArg (fun M : JointTransverse→L[ℝ]MovingInput=>M u)
      ((L.hasFDerivAt.comp x A.fderiv.differentiableAt.hasFDerivAt).fderiv)
  change fderiv ℝ (fun z=>fderiv ℝ X z (measuredTemporalDirs j)) x (measuredTemporalDirs i)=
    fderiv ℝ (fun z=>fderiv ℝ X z (measuredTemporalDirs i)) x (measuredTemporalDirs j)
  rw [D,D]
  exact A.contDiffAt.isSymmSndFDerivAt_of_omega _ _

private def temporalCanonicalRows (t : ℝ) (x : Fin 3→ℝ) (b : Fin 3→Fin 3→ℝ)
    (marks : Fin 3→ℝ) : Fin 13→ℝ :=
  Fin.addCases (m:=10) (n:=3) (Fin.addCases (m:=4) (n:=6) (Fin.cases t x)
    (fun i=>b (threeSpatialPairs i).1 (threeSpatialPairs i).2)) marks

private theorem temporalConcreteRowSwap (t : ℝ) (x : Fin 3→ℝ) (b : Fin 3→Fin 3→ℝ)
    (M : Fin 3→ℝ) (H : b 0 1=b 1 0) (i : Fin 13) :
    temporalCanonicalRows t (x ∘ temporalNativeTangentialSwap)
      (fun j k=>b (temporalNativeTangentialSwap j) (temporalNativeTangentialSwap k)) M i =
    temporalCanonicalRows t x b M (temporalNativeRowPerm i) := by
  fin_cases i
  all_goals first | rfl | exact H

theorem original_temporal_native_measured_rank_row_permutation
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (F : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) j.point)
    (H : j.spatialSecond 0 1=j.spatialSecond 1 0) :
    analyticCKMatrix p (temporalNativeSwapLower j) N =
      (analyticCKMatrix p j N).submatrix temporalNativeRowPerm id := by
  have S : actualLowerSpatial p j 0 1=actualLowerSpatial p j 1 0 := by
    unfold actualLowerSpatial actualChartLowerSecond
    rw [H,raised_connection_torsion_free F.lab F.compact F.inverse F.inverseOn]
  apply Matrix.ext
  intro i k
  let W:=offsetBasis k
  let L:=actualChartVelocity p j.point W
  let t:=targetPair p.κ L (actualChartVelocity p j.point j.sRate)
  let x:=fun a=>targetPair p.κ L (actualChartVelocity p j.point (j.spatialRate a))
  let b:=fun a d=>2*targetPair p.κ L (actualLowerSpatial p j a d)
  let m : Fin 3→ℝ :=
    ![covectorP (movingActualMark p) (j.point,j.spatialRate 2) W,
      localJetQ (movingActualMark p) j.angular W,targetPair p.κ L N]
  have Lower (a d : Fin 3) : actualLowerSpatial p (temporalNativeSwapLower j) a d =
      actualLowerSpatial p j (temporalNativeTangentialSwap a) (temporalNativeTangentialSwap d) := by
    unfold actualLowerSpatial
    rfl
  have hM : (temporalNativeSwapLower j).angular=j.angular := rfl
  have hB : b 0 1=b 1 0 := congrArg (fun A=>2*targetPair p.κ L A) S
  have row : analyticCKMatrix p (temporalNativeSwapLower j) N i k =
      temporalCanonicalRows t (x ∘ temporalNativeTangentialSwap)
        (fun a d=>b (temporalNativeTangentialSwap a) (temporalNativeTangentialSwap d)) m i := by
    unfold analyticCKMatrix lowerGramLeft temporalCanonicalRows
    rw [Matrix.of_apply,hM]
    simp_rw [Lower]
    rfl
  rw [row,temporalConcreteRowSwap t x b m hB]
  rfl

theorem original_temporal_native_measured_rank_survives_slot_order
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (F : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) j.point)
    (H : j.spatialSecond 0 1=j.spatialSecond 1 0)
    (R : (analyticCKMatrix p j N).det≠0) :
    (analyticCKMatrix p (temporalNativeSwapLower j) N).det≠0 := by
  rw [original_temporal_native_measured_rank_row_permutation p j N F H,Matrix.det_permute]
  exact mul_ne_zero ((Equiv.Perm.sign temporalNativeRowPerm).isUnit.map (Int.castRingHom ℝ)).ne_zero R

#print axioms original_analytic_incoming_temporal_ordinary_second_symm
#print axioms original_temporal_native_measured_rank_row_permutation
#print axioms original_temporal_native_measured_rank_survives_slot_order
end
end SAQG.Sections.Gravity.MaterialExterior
