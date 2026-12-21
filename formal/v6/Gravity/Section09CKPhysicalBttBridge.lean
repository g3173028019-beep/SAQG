import Gravity.Section09NativeTemporalBttControl
import CK.ActualTemporalFourthJet

/-! Feed the actual quadratic-driven CK solution jets into the physical
B_tt chart response. This is not a new existence assumption, nor a
hypothesized covariant fourth tangent. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialExterior
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialCurl SAQG.Quantum.CompactReference
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000

theorem original_CK_fourth_jet_actual_pure_temporal_Btt
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (τ : RingControls)
    (X Y : TX W→MovingInput) (x : W) (I : Set ℝ) (I₀ : 0∈I) (IO : IsOpen I)
    (AX : ∀ t∈I,AnalyticAt ℝ X (t,x)) (AY : ∀ t∈I,AnalyticAt ℝ Y (t,x))
    (phys : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X (0,x)))
    (base : j.point=X (0,x))
    (low : ∀ n≤3,jet eₜ n Y (0,x)=jet eₜ n X (0,x))
    (four : jet eₜ 4 Y (0,x)=jet eₜ 4 X (0,x)+actualTemporalControlRate p j N (τ 0,τ 1)) :
    let A := actualNativeTemporalBtt p (fun t=>X (t,x))
    let A' := actualNativeTemporalBtt p (fun t=>Y (t,x))
    let Z := originalNativeFourthTangent p j N τ
    (∀ i,iteratedDeriv 2 (fun t=>(A' t).1 i) 0-
        iteratedDeriv 2 (fun t=>(A t).1 i) 0=Z.1 i) ∧
    (iteratedDeriv 2 (fun t=>(A' t).2) 0-iteratedDeriv 2 (fun t=>(A t).2) 0=Z.2) := by
  intro A A' Z
  let X₀ : ℝ→MovingInput := fun t=>X (t,x)
  let Y₀ : ℝ→MovingInput := fun t=>Y (t,x)
  have X4 : ContDiffAt ℝ 4 X₀ 0 := ((AX 0 I₀).contDiffAt.comp 0
    (contDiffAt_id.prodMk contDiffAt_const)).of_le le_top
  have Y4 : ContDiffAt ℝ 4 Y₀ 0 := ((AY 0 I₀).contDiffAt.comp 0
    (contDiffAt_id.prodMk contDiffAt_const)).of_le le_top
  have low' (n : ℕ) (hn : n≤3) : iteratedDeriv n Y₀ 0=iteratedDeriv n X₀ 0 :=
    (iteratedDeriv_time_line I IO x Y AY n I₀).trans
      ((low n hn).trans (iteratedDeriv_time_line I IO x X AX n I₀).symm)
  have four' : iteratedDeriv 4 Y₀ 0=iteratedDeriv 4 X₀ 0+actualTemporalControlRate p j N (τ 0,τ 1) := by
    rw [show iteratedDeriv 4 Y₀ 0=jet eₜ 4 Y (0,x) from iteratedDeriv_time_line I IO x Y AY 4 I₀,
      show iteratedDeriv 4 X₀ 0=jet eₜ 4 X (0,x) from iteratedDeriv_time_line I IO x X AX 4 I₀,four]
  have R := original_actual_native_Btt_fourth_temporal_response p X₀ Y₀ 0
    X4 Y4 phys low' _ four'
  have ZR : Z=actualChartVelocity p (X₀ 0) (actualTemporalControlRate p j N (τ 0,τ 1)) := by
    change Z=actualChartVelocity p (X (0,x)) (actualTemporalControlRate p j N (τ 0,τ 1))
    rw [←base]
    exact original_actual_temporal_control_native_tangent_readback p j N τ
  rwa [ZR]

#print axioms original_CK_fourth_jet_actual_pure_temporal_Btt
end
end SAQG.Sections.Gravity.MaterialGramConnection
