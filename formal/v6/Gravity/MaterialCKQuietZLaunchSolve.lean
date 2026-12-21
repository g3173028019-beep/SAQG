
import Gravity.MaterialCKSpatialCompletions
import Gravity.MaterialInitialVelocityAnalytic

/-! Literal §9 z launch: solve the completed finite linear data at a
single native lower jet, and then correct the exact squared norm along
its independent norm-control direction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 670000
open Matrix Filter Set
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialInitialVelocity

set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
attribute [local irreducible] actualChartVelocity offsetTangentLinear actualLowerSpatial
  originalZCompleted analyticCKMatrix targetPair covectorP localJetQ

def zLaunchLinearRows (p : ChartParameters) (j : LowerCKJet) :
    MovingInput →ₗ[ℝ] (Fin 4→ℝ) := by
  let L : MovingInput →ₗ[ℝ] Tangent :=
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
  let R : Fin 4 → MovingInput →ₗ[ℝ] ℝ :=
    ![(targetLowering p.κ (actualChartVelocity p j.point (j.spatialRate 2))).comp L,
      (2:ℝ) • (targetLowering p.κ (actualLowerSpatial p j 2 2)).comp L,
      (covectorP (movingActualMark p) (j.point,j.spatialRate 2)).toLinearMap,
      (localJetQ (movingActualMark p) j.angular).toLinearMap]
  exact LinearMap.pi R

private theorem actual_z_velocity_add (p : ChartParameters) (j : LowerCKJet) (u v : MovingInput) :
    actualChartVelocity p j.point (u+v)=actualChartVelocity p j.point u+actualChartVelocity p j.point v := by
  unfold actualChartVelocity
  exact targetVelocity_add _ _ _ u v j.point

private theorem actual_z_offset_scale (p : ChartParameters) (j : LowerCKJet) (r : ℝ) (w : FieldOffsets) :
    actualChartVelocity p j.point (r • offsetDirection w)=r • offsetTangentLinear p j.point w := by
  change actualChartVelocity p j.point (r • offsetInclusion w)=_
  rw [←map_smul]
  have E : ∀ a : FieldOffsets, actualChartVelocity p j.point (offsetInclusion a)=
    offsetTangentLinear p j.point a := by intro a; unfold actualChartVelocity offsetTangentLinear; rfl
  rw [E,map_smul]

theorem original_z_launch_linear_rows_literal (p : ChartParameters) (j : LowerCKJet) (u : MovingInput) :
    let V := actualChartVelocity p j.point u
    zLaunchLinearRows p j u =
      ![targetPair p.κ V (actualChartVelocity p j.point (j.spatialRate 2)),
        2*targetPair p.κ V (actualLowerSpatial p j 2 2),
        covectorP (movingActualMark p) (j.point,j.spatialRate 2) u,
        localJetQ (movingActualMark p) j.angular u] := by
  funext i
  fin_cases i <;> simp only [zLaunchLinearRows,LinearMap.pi_apply,
    Matrix.cons_val_zero',Matrix.cons_val_succ',LinearMap.comp_apply,
    LinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.coe_coe,targetLowering,
    LinearMap.coe_mk,AddHom.coe_mk]

private theorem zLaunchRows_offset (p : ChartParameters) (j : LowerCKJet)
    (w : FieldOffsets) (i : Fin 4) :
    zLaunchLinearRows p j (offsetDirection w) i=originalZStageReadings p j w i.succ := by
  rw [original_z_launch_linear_rows_literal]
  unfold originalZStageReadings
  rw [Matrix.cons_val_succ]

def zLaunchNormRequest : Fin 13→ℝ := ![1,0,0,0,0,0,0,0,0,0,0,0,0]
def zLaunchLinearRequest (b q : ℝ) : Fin 13→ℝ := ![0,0,0,b,q,0,0,0,0,0,0,0,0]

def zLaunchNormOffset (p : ChartParameters) (j : LowerCKJet) (N : Tangent) : FieldOffsets :=
  (originalZCompleted p j N)⁻¹ *ᵥ zLaunchNormRequest

def zLaunchLinearOffset (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (b q : ℝ) : FieldOffsets :=
  (originalZCompleted p j N)⁻¹ *ᵥ zLaunchLinearRequest b q

/-- Only the eight unused completion readings of the offset correction
are set to zero; the norm direction is obtained from the same matrix. -/
theorem original_z_launch_controls_exact_rows (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (h : (analyticCKMatrix p j N).det≠0) (b q : ℝ) :
    let w := zLaunchNormOffset p j N
    let v := zLaunchLinearOffset p j N b q
    targetPair p.κ (offsetTangentLinear p j.point w)
      (actualChartVelocity p j.point (j.spatialRate 0))=1 ∧
    targetPair p.κ (offsetTangentLinear p j.point v)
      (actualChartVelocity p j.point (j.spatialRate 0))=0 ∧
    zLaunchLinearRows p j (offsetDirection w)=0 ∧
    zLaunchLinearRows p j (offsetDirection v)=![0,0,b,q] := by
  dsimp only
  have e (a : FieldOffsets) : actualChartVelocity p j.point (offsetDirection a)=
      offsetTangentLinear p j.point a := by unfold actualChartVelocity offsetTangentLinear; rfl
  have hn := original_Z_solved_actual_stage_rows p j N h zLaunchNormRequest
  have hl := original_Z_solved_actual_stage_rows p j N h (zLaunchLinearRequest b q)
  have hnn := hn 0
  have hll := hl 0
  change targetPair p.κ (actualChartVelocity p j.point (offsetDirection (zLaunchNormOffset p j N)))
    (actualChartVelocity p j.point (j.spatialRate 0))=1 at hnn
  change targetPair p.κ (actualChartVelocity p j.point (offsetDirection (zLaunchLinearOffset p j N b q)))
    (actualChartVelocity p j.point (j.spatialRate 0))=0 at hll
  rw [e] at hnn hll
  refine ⟨hnn,hll,?_,?_⟩
  · funext i
    rw [zLaunchRows_offset]
    fin_cases i <;> (exact hn _)
  · funext i
    rw [zLaunchRows_offset]
    fin_cases i <;> (exact hl _)

def zLaunchStableRoot (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (b q g : ℝ) : ℝ :=
  let W := offsetTangentLinear p j.point (zLaunchNormOffset p j N)
  let V := actualChartVelocity p j.point
    (j.spatialRate 0+offsetDirection (zLaunchLinearOffset p j N b q))
  stableVelocityRoot (targetPair p.κ W W) (2*targetPair p.κ V W)
    (targetPair p.κ V V-g)

def originalZLaunchVelocity (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (b q g : ℝ) : MovingInput :=
  (j.spatialRate 0+offsetDirection (zLaunchLinearOffset p j N b q))+
    zLaunchStableRoot p j N b q g • offsetDirection (zLaunchNormOffset p j N)

private theorem zLaunch_pair_expand (κ a : ℝ) (V W : Tangent) :
    targetPair κ (V+a • W) (V+a • W) =
      targetPair κ V V+ (2*targetPair κ V W)*a + targetPair κ W W*a^2 := by
  have L : ∀ X Y, targetPair κ (a • X) Y=a*targetPair κ X Y :=
    fun X Y=>(targetLowering κ Y).map_smul a X
  have R : ∀ X Y, targetPair κ X (a • Y)=a*targetPair κ X Y := by
    intro X Y
    rw [targetPair_symm κ X (a • Y),L,targetPair_symm κ Y X]
  rw [targetPair_add_left]
  rw [targetPair_add_right, L, targetPair_add_right,R,R,targetPair_symm κ W V]
  ring

/-- The four linear conditions and the nonlinear norm belong to one
and the same actual analytic lower jet and one physical native velocity. -/
theorem original_Z_launch_exact_metric_mark (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (h : (analyticCKMatrix p j N).det≠0) (b q g : ℝ)
    (pos : let W := offsetTangentLinear p j.point (zLaunchNormOffset p j N)
      let V := actualChartVelocity p j.point
        (j.spatialRate 0+offsetDirection (zLaunchLinearOffset p j N b q))
      0<2*targetPair p.κ V W)
    (disc : let W := offsetTangentLinear p j.point (zLaunchNormOffset p j N)
      let V := actualChartVelocity p j.point
        (j.spatialRate 0+offsetDirection (zLaunchLinearOffset p j N b q))
      0<velocityDisc (targetPair p.κ W W) (2*targetPair p.κ V W) (targetPair p.κ V V-g)) :
    let u := originalZLaunchVelocity p j N b q g
    targetPair p.κ (actualChartVelocity p j.point u) (actualChartVelocity p j.point u)=g ∧
      zLaunchLinearRows p j u=zLaunchLinearRows p j (j.spatialRate 0)+![0,0,b,q] := by
  dsimp only at pos disc ⊢
  let w := zLaunchNormOffset p j N
  let v := zLaunchLinearOffset p j N b q
  let W := offsetTangentLinear p j.point w
  let u₀ := j.spatialRate 0+offsetDirection v
  let V := actualChartVelocity p j.point u₀
  let a := zLaunchStableRoot p j N b q g
  have ⟨_,_,wL,vL⟩ := original_z_launch_controls_exact_rows p j N h b q
  have E : actualChartVelocity p j.point (u₀+a • offsetDirection w)=V+a • W := by
    rw [actual_z_velocity_add,actual_z_offset_scale]
  change targetPair p.κ (actualChartVelocity p j.point (u₀+a • offsetDirection w))
    (actualChartVelocity p j.point (u₀+a • offsetDirection w))=g ∧ _
  refine ⟨?_,?_⟩
  · rw [E,zLaunch_pair_expand]
    have A : targetPair p.κ W W*a^2+(2*targetPair p.κ V W)*a+(targetPair p.κ V V-g)=0 :=
      (original_velocity_quadratic_root _ _ _ pos disc).1
    linarith only [A]
  · change zLaunchLinearRows p j (j.spatialRate 0+offsetDirection v+a • offsetDirection w)=_
    rw [map_add,map_add,map_smul,wL,smul_zero,add_zero,vL]

theorem original_z_launch_quiet_root_is_regular (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (h : (analyticCKMatrix p j N).det≠0) :
    let W := offsetTangentLinear p j.point (zLaunchNormOffset p j N)
    let V := actualChartVelocity p j.point (j.spatialRate 0+
      offsetDirection (zLaunchLinearOffset p j N 0 0))
    let g := targetPair p.κ (actualChartVelocity p j.point (j.spatialRate 0))
      (actualChartVelocity p j.point (j.spatialRate 0))
    2*targetPair p.κ V W=2 ∧
      velocityDisc (targetPair p.κ W W) (2*targetPair p.κ V W) (targetPair p.κ V V-g)=4 ∧
      originalZLaunchVelocity p j N 0 0 g=j.spatialRate 0 := by
  have zeroRequest : zLaunchLinearRequest 0 0=0 := by
    funext i
    fin_cases i <;> rfl
  have zeroOffset : zLaunchLinearOffset p j N 0 0=0 := by
    unfold zLaunchLinearOffset
    rw [zeroRequest,Matrix.mulVec_zero]
  have zeroDir : offsetDirection (0:FieldOffsets)=0 := rfl
  have u : j.spatialRate 0+offsetDirection (zLaunchLinearOffset p j N 0 0)=j.spatialRate 0 := by
    rw [zeroOffset,zeroDir,add_zero]
  dsimp only
  rw [u]
  have n := (original_z_launch_controls_exact_rows p j N h 0 0).1
  rw [targetPair_symm p.κ (actualChartVelocity p j.point (j.spatialRate 0)),n]
  refine ⟨by norm_num,by norm_num [velocityDisc],?_⟩
  unfold originalZLaunchVelocity zLaunchStableRoot
  rw [u]
  dsimp only
  rw [sub_self]
  simp [stableVelocityRoot]

#print axioms original_z_launch_linear_rows_literal
#print axioms original_z_launch_controls_exact_rows
#print axioms original_Z_launch_exact_metric_mark
#print axioms original_z_launch_quiet_root_is_regular
end SAQG.Sections.Gravity.MaterialGramConnection

