import Gravity.MaterialCKSpatialAnalytic
import Gravity.MaterialInitialVelocityAnalytic

/-! Original §9's first x velocity on the transferred z Cauchy slice.
The x direction in the completed matrix is a reference velocity; the z
and y directions and the zz,zy,yy forms are the actual incoming jets.
The five unused projections fix the completion, not the physical data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Filter Set
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialInitialVelocity
open SAQG.Sections.Gravity.MaterialGramProjection
open SAQG.Quantum.CompactReference
set_option linter.constructorNameAsVariable false
attribute [local irreducible] actualChartVelocity offsetTangentLinear actualLowerSpatial
  originalXCompleted analyticCKMatrix targetPair covectorP localJetQ

private def xLaunchNativeTangent (p : ChartParameters) (j : LowerCKJet) :
    MovingInput →ₗ[ℝ] Tangent :=
  { toFun := actualChartVelocity p j.point
    map_add' := by
      intro u v
      unfold actualChartVelocity
      exact targetVelocity_add _ _ _ u v j.point
    map_smul' := by
      intro c v
      unfold actualChartVelocity
      apply Prod.ext
      · funext i
        exact map_smul (fderiv ℝ (fun r=>movingLaboratory p r i) j.point) c v
      · change movingInv p j.point*fderiv ℝ (movingU p) j.point (c • v)=
          c • (movingInv p j.point*fderiv ℝ (movingU p) j.point v)
        rw [map_smul,Matrix.mul_smul] }

def xLaunchLinearRows (p : ChartParameters) (j : LowerCKJet) :
    MovingInput →ₗ[ℝ] (Fin 7→ℝ) :=
  let L := xLaunchNativeTangent p j
  LinearMap.pi ![
    (targetLowering p.κ (actualChartVelocity p j.point (j.spatialRate 0))).comp L,
    (targetLowering p.κ (actualChartVelocity p j.point (j.spatialRate 2))).comp L,
    (2:ℝ) • (targetLowering p.κ (actualLowerSpatial p j 0 0)).comp L,
    (2:ℝ) • (targetLowering p.κ (actualLowerSpatial p j 0 2)).comp L,
    (2:ℝ) • (targetLowering p.κ (actualLowerSpatial p j 2 2)).comp L,
    (covectorP (movingActualMark p) (j.point,j.spatialRate 2)).toLinearMap,
    (localJetQ (movingActualMark p) j.angular).toLinearMap]

theorem original_x_launch_linear_rows_literal (p : ChartParameters) (j : LowerCKJet) (u : MovingInput) :
    let V := actualChartVelocity p j.point u
    xLaunchLinearRows p j u =
      ![targetPair p.κ V (actualChartVelocity p j.point (j.spatialRate 0)),
        targetPair p.κ V (actualChartVelocity p j.point (j.spatialRate 2)),
        2*targetPair p.κ V (actualLowerSpatial p j 0 0),
        2*targetPair p.κ V (actualLowerSpatial p j 0 2),
        2*targetPair p.κ V (actualLowerSpatial p j 2 2),
        covectorP (movingActualMark p) (j.point,j.spatialRate 2) u,
        localJetQ (movingActualMark p) j.angular u] := by
  funext i
  fin_cases i <;> simp only [xLaunchLinearRows,xLaunchNativeTangent,LinearMap.pi_apply,
    Matrix.cons_val_zero',Matrix.cons_val_succ',LinearMap.comp_apply,LinearMap.smul_apply,
    smul_eq_mul,ContinuousLinearMap.coe_coe,targetLowering,LinearMap.coe_mk,AddHom.coe_mk]

private theorem xLaunchRows_offset (p : ChartParameters) (j : LowerCKJet)
    (w : FieldOffsets) (i : Fin 7) :
    xLaunchLinearRows p j (offsetDirection w) i=originalXStageReadings p j w i.succ := by
  rw [original_x_launch_linear_rows_literal]
  unfold originalXStageReadings
  rw [Matrix.cons_val_succ]

def xLaunchNormRequest : Fin 13→ℝ := Fin.cases 1 0
def xLaunchRowsRequest (r : Fin 7→ℝ) (c : Fin 5→ℝ) : Fin 13→ℝ :=
  Fin.cases (motive:=fun _=>ℝ) 0 (fun i=>Fin.addCases (m:=7) (n:=5) (motive:=fun _=>ℝ) r c i)

def xLaunchNormOffset (p : ChartParameters) (j : LowerCKJet) (N : Tangent) : FieldOffsets :=
  (originalXCompleted p j N)⁻¹ *ᵥ xLaunchNormRequest

def xLaunchLinearOffset (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (r : Fin 7→ℝ) (c : Fin 5→ℝ) : FieldOffsets :=
  (originalXCompleted p j N)⁻¹ *ᵥ xLaunchRowsRequest r c

theorem original_x_launch_controls_exact_rows (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (rank : (analyticCKMatrix p j N).det≠0) (r : Fin 7→ℝ) (c : Fin 5→ℝ) :
    let w := xLaunchNormOffset p j N
    let v := xLaunchLinearOffset p j N r c
    targetPair p.κ (offsetTangentLinear p j.point w)
      (actualChartVelocity p j.point (j.spatialRate 1))=1 ∧
    targetPair p.κ (offsetTangentLinear p j.point v)
      (actualChartVelocity p j.point (j.spatialRate 1))=0 ∧
    xLaunchLinearRows p j (offsetDirection w)=0 ∧ xLaunchLinearRows p j (offsetDirection v)=r := by
  dsimp only
  have e (a : FieldOffsets) : actualChartVelocity p j.point (offsetDirection a)=
      offsetTangentLinear p j.point a := by unfold actualChartVelocity offsetTangentLinear; rfl
  have hn := original_X_solved_actual_stage_rows p j N rank xLaunchNormRequest
  have hl := original_X_solved_actual_stage_rows p j N rank (xLaunchRowsRequest r c)
  have zn := hn 0
  have zl := hl 0
  change targetPair p.κ (actualChartVelocity p j.point (offsetDirection (xLaunchNormOffset p j N)))
    (actualChartVelocity p j.point (j.spatialRate 1))=1 at zn
  change targetPair p.κ (actualChartVelocity p j.point (offsetDirection (xLaunchLinearOffset p j N r c)))
    (actualChartVelocity p j.point (j.spatialRate 1))=0 at zl
  rw [e] at zn zl
  refine ⟨zn,zl,?_,?_⟩
  · funext i
    rw [xLaunchRows_offset]
    fin_cases i <;> exact hn _
  · funext i
    rw [xLaunchRows_offset]
    fin_cases i <;> exact hl _

def xLaunchStableRoot (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (r : Fin 7→ℝ) (c : Fin 5→ℝ) (g : ℝ) : ℝ :=
  let W := offsetTangentLinear p j.point (xLaunchNormOffset p j N)
  let V := actualChartVelocity p j.point
    (j.spatialRate 1+offsetDirection (xLaunchLinearOffset p j N r c))
  stableVelocityRoot (targetPair p.κ W W) (2*targetPair p.κ V W) (targetPair p.κ V V-g)

def originalXLaunchVelocity (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (r : Fin 7→ℝ) (c : Fin 5→ℝ) (g : ℝ) : MovingInput :=
  j.spatialRate 1+offsetDirection (xLaunchLinearOffset p j N r c)+
    xLaunchStableRoot p j N r c g • offsetDirection (xLaunchNormOffset p j N)

private theorem xLaunch_pair_expand (κ a : ℝ) (V W : Tangent) :
    targetPair κ (V+a • W) (V+a • W)=
      targetPair κ V V+(2*targetPair κ V W)*a+targetPair κ W W*a^2 := by
  have L : ∀ X Y, targetPair κ (a • X) Y=a*targetPair κ X Y :=
    fun X Y=>(targetLowering κ Y).map_smul a X
  have R : ∀ X Y, targetPair κ X (a • Y)=a*targetPair κ X Y := by
    intro X Y
    rw [targetPair_symm κ X (a • Y),L,targetPair_symm κ Y X]
  rw [targetPair_add_left,targetPair_add_right,L,targetPair_add_right,R,R,targetPair_symm κ W V]
  ring

theorem original_X_launch_exact_metric_mark (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (rank : (analyticCKMatrix p j N).det≠0) (r : Fin 7→ℝ) (c : Fin 5→ℝ) (g : ℝ)
    (pos : let W := offsetTangentLinear p j.point (xLaunchNormOffset p j N)
      let V := actualChartVelocity p j.point (j.spatialRate 1+offsetDirection (xLaunchLinearOffset p j N r c))
      0<2*targetPair p.κ V W)
    (disc : let W := offsetTangentLinear p j.point (xLaunchNormOffset p j N)
      let V := actualChartVelocity p j.point (j.spatialRate 1+offsetDirection (xLaunchLinearOffset p j N r c))
      0<velocityDisc (targetPair p.κ W W) (2*targetPair p.κ V W) (targetPair p.κ V V-g)) :
    let u := originalXLaunchVelocity p j N r c g
    let v := actualChartVelocity p j.point u
    targetPair p.κ v v=g ∧ xLaunchLinearRows p j u=xLaunchLinearRows p j (j.spatialRate 1)+r ∧
      u.1=(j.spatialRate 1).1 := by
  dsimp only at pos disc ⊢
  let w := xLaunchNormOffset p j N
  let h := xLaunchLinearOffset p j N r c
  let u := j.spatialRate 1+offsetDirection h
  let a := xLaunchStableRoot p j N r c g
  let V := actualChartVelocity p j.point u
  let W := offsetTangentLinear p j.point w
  have E : actualChartVelocity p j.point (u+a • offsetDirection w)=V+a • W := by
    change xLaunchNativeTangent p j (u+a • offsetDirection w)=_
    rw [map_add,map_smul]
    change V + a • actualChartVelocity p j.point (offsetDirection w)=V+a • W
    unfold W actualChartVelocity offsetTangentLinear
    rfl
  obtain ⟨_,_,wn,hl⟩ := original_x_launch_controls_exact_rows p j N rank r c
  change targetPair p.κ (actualChartVelocity p j.point (u+a • offsetDirection w))
    (actualChartVelocity p j.point (u+a • offsetDirection w))=g ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [E,xLaunch_pair_expand]
    have A : targetPair p.κ W W*a^2+(2*targetPair p.κ V W)*a+(targetPair p.κ V V-g)=0 :=
      (original_velocity_quadratic_root _ _ _ pos disc).1
    linarith only [A]
  · change xLaunchLinearRows p j (j.spatialRate 1+offsetDirection h+a • offsetDirection w)=_
    rw [map_add,map_add,map_smul,wn,smul_zero,add_zero,hl]
  · simp [originalXLaunchVelocity,offsetDirection,Prod.add_def,Prod.smul_def]

theorem original_x_launch_reference_is_regular (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (rank : (analyticCKMatrix p j N).det≠0) :
    let W := offsetTangentLinear p j.point (xLaunchNormOffset p j N)
    let V := actualChartVelocity p j.point (j.spatialRate 1+
      offsetDirection (xLaunchLinearOffset p j N 0 0))
    let g := targetPair p.κ (actualChartVelocity p j.point (j.spatialRate 1))
      (actualChartVelocity p j.point (j.spatialRate 1))
    2*targetPair p.κ V W=2 ∧
      velocityDisc (targetPair p.κ W W) (2*targetPair p.κ V W) (targetPair p.κ V V-g)=4 ∧
      originalXLaunchVelocity p j N 0 0 g=j.spatialRate 1 := by
  have Z : xLaunchRowsRequest 0 0=0 := by
    funext i
    fin_cases i <;> rfl
  have Q : xLaunchLinearOffset p j N 0 0=0 := by
    unfold xLaunchLinearOffset
    rw [Z,Matrix.mulVec_zero]
  have E : j.spatialRate 1+offsetDirection (xLaunchLinearOffset p j N 0 0)=j.spatialRate 1 := by
    rw [Q,show offsetDirection (0:FieldOffsets)=0 from rfl,add_zero]
  dsimp only
  rw [E]
  have H := (original_x_launch_controls_exact_rows p j N rank 0 0).1
  rw [targetPair_symm p.κ (actualChartVelocity p j.point (j.spatialRate 1)),H]
  refine ⟨by norm_num,by norm_num [velocityDisc],?_⟩
  unfold originalXLaunchVelocity xLaunchStableRoot
  rw [E]
  dsimp only
  rw [sub_self]
  simp [stableVelocityRoot]

#print axioms original_x_launch_linear_rows_literal
#print axioms original_x_launch_controls_exact_rows
#print axioms original_X_launch_exact_metric_mark
#print axioms original_x_launch_reference_is_regular
end SAQG.Sections.Gravity.MaterialGramConnection
