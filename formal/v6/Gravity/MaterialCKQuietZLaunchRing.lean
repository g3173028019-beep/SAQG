
import Gravity.MaterialCKQuietZLaunchAnalytic
import Gravity.MaterialCKQuietZLaunchBaseline
import Gravity.MaterialCKQuietZLaunchReturn
import Gravity.MaterialCKRingSeedAnalytics
import Gravity.MaterialQuietRankAtSource

/-! The literal admissible quiet ring and signed sine drive give actual
local joint angle/tilt analytic launch data for the original z step.
This endpoint supplies first-order data, not the spatial CK evolution. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Matrix Filter Set
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference (meridian_tube_exists)
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
set_option backward.isDefEq.respectTransparency true
set_option linter.constructorNameAsVariable false

attribute [local irreducible] analyticCKMatrix movingLaboratory movingU movingInv
  movingActualMark targetPair actualChartVelocity actualLowerSpatial

theorem original_actual_quiet_z_completed_rank (ref : Reference) (hp : SourceRange ref) (y : ℝ) :
    (analyticCKMatrix (physicalQuietParams ref ref.η) (chosenQuietCompletionJet y)
      (quietPhysicalSeed ref 2 y)).det≠0 ∧
    (originalZCompleted (physicalQuietParams ref ref.η) (chosenQuietCompletionJet y)
      (quietPhysicalSeed ref 2 y)).det≠0 := by
  have J : chosenQuietCompletionJet y=actualQuietCKJet y := rfl
  have N : quietPhysicalSeed ref 2 y=actualQuietCompletion (quietRefAt ref y) ref.η := rfl
  have H := literal_quiet_reference_CK_nonsingular (quietRefAt ref y)
    (original_quiet_ring_ref_range ref hp y)
  have rank : (analyticCKMatrix (physicalQuietParams ref ref.η) (chosenQuietCompletionJet y)
      (quietPhysicalSeed ref 2 y)).det≠0 := by
    rw [J,N]
    exact H
  exact ⟨rank,(original_spatial_stage_completions_nonsingular _ _ _ rank).1⟩

theorem original_actual_quiet_z_source_field_and_mark (ref : Reference) (hp : SourceRange ref) (y : ℝ) :
    let c := physicalQuietParams ref ref.η
    let j := chosenQuietCompletionJet y
    AnalyticFieldAt (movingLaboratory c) (movingU c) (movingInv c) j.point ∧
      AnalyticAt ℝ (movingActualMark c) (j.point,j.spatialRate 2) := by
  intro c j
  obtain ⟨R,hR,tube⟩ := meridian_tube_exists ref.S0 ref.d hp.radius
  have z : cx j.point∈Ioo (-R) R := ⟨neg_lt_zero.mpr hR,hR⟩
  have F := actual_moving_full_target_analytic c (moving_actual_field_analytic c R hR hp.dpos.ne' tube _ z)
  have n : 0<normSq c.κ (lieRate (movingU c) (movingInv c) (j.spatialRate 2) j.point) := by
    change 0<normSq c.κ (lieRate (movingU c) (movingInv c) (nativeQuietDirection 0 0 0 1)
      (materialRingPoint y,0))
    rw [literal_quiet_angular_compact_current c y F.compact]
    unfold normSq
    rw [pair_conjugation _ _ _ _ _ (G_inverse 0 c.θ 0)]
    change 0<normSq c.κ (J y)
    rw [actual_J_norm]
    have hc : 0<c.κ := hp.κpos
    positivity
  exact ⟨F,actual_moving_mark_analytic c R hR hp.dpos.ne' hp.apos.ne' hp.mix tube j.point
    (j.spatialRate 2) z n⟩

def originalQuietZHarmonicCauchyRate (ref : Reference) (n : ℕ) (a : ℝ×ℝ) : MovingInput :=
  originalZLaunchVelocity (physicalQuietParams ref ref.η) (chosenQuietCompletionJet a.1)
    (quietPhysicalSeed ref 2 a.1) (sourceZLaunch n a.2 a.1) (-(a.2*Real.cos (n*a.1))) 1

theorem original_actual_quiet_z_harmonic_preparation (ref : Reference) (hp : SourceRange ref)
    (n : ℕ) (hn : n≠0) (y : ℝ) :
    AnalyticAt ℝ (originalQuietZHarmonicCauchyRate ref n) (y,0) ∧
    (∀ᶠ a : ℝ×ℝ in 𝓝 (y,0),
      let c := physicalQuietParams ref ref.η
      let j := chosenQuietCompletionJet a.1
      let u := originalQuietZHarmonicCauchyRate ref n a
      targetPair c.κ (actualChartVelocity c j.point u) (actualChartVelocity c j.point u)=1 ∧
      zLaunchLinearRows c j u=![0,0,sourceZLaunch n a.2 a.1,-deriv (sourceZLaunch n a.2) a.1]) := by
  let c := physicalQuietParams ref ref.η
  let j (a : ℝ×ℝ) := chosenQuietCompletionJet a.1
  let W (a : ℝ×ℝ) := quietPhysicalSeed ref 2 a.1
  let b (a : ℝ×ℝ) := sourceZLaunch n a.2 a.1
  let q (a : ℝ×ℝ) := -(a.2*Real.cos (n*a.1))
  let x : ℝ×ℝ := (y,0)
  have A := original_quiet_completion_jet_analytic y
  have hfst : AnalyticAt ℝ (fun a : ℝ×ℝ=>a.1) x := analyticAt_fst
  have hj : AnalyticCKJetAt j x := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact AnalyticAt.comp (f:=fun a : ℝ×ℝ=>a.1) A.point hfst
    · exact AnalyticAt.comp (f:=fun a : ℝ×ℝ=>a.1) A.sRate hfst
    · intro i; exact AnalyticAt.comp (f:=fun a : ℝ×ℝ=>a.1) (A.space i) hfst
    · intro i k; exact AnalyticAt.comp (f:=fun a : ℝ×ℝ=>a.1) (A.space2 i k) hfst
    · intro i; exact AnalyticAt.comp (f:=fun a : ℝ×ℝ=>a.1) (A.mixed i) hfst
  have S := original_all_quiet_physical_seeds_analytic ref hp 2 y
  have hW : AnalyticTangent W x := by
    refine ⟨?_,?_⟩
    · intro i; exact AnalyticAt.comp (f:=fun a : ℝ×ℝ=>a.1) (S.1 i) hfst
    · exact AnalyticAt.comp (f:=fun a : ℝ×ℝ=>a.1) S.2 hfst
  have hsnd : AnalyticAt ℝ (fun a : ℝ×ℝ=>a.2) x := analyticAt_snd
  have na : AnalyticAt ℝ (fun a : ℝ×ℝ=>(n:ℝ)*a.1) x := analyticAt_const.mul hfst
  have hb : AnalyticAt ℝ b x := (hsnd.mul (Real.analyticAt_sin.comp na)).div_const
  have hq : AnalyticAt ℝ q x := (hsnd.mul (Real.analyticAt_cos.comp na)).neg
  have F := original_actual_quiet_z_source_field_and_mark ref hp y
  have base := original_quiet_z_launch_baseline ref hp y F.2
  have rank := (original_actual_quiet_z_completed_rank ref hp y).1
  have H := original_Z_launch_analytic_near_quiet c (j:=j) (N:=W) (b:=b) (q:=q)
    (g:=fun _=>1) (x:=x) hj hW hb hq analyticAt_const F.1 F.2 rank
    (by simp [b,x,sourceZLaunch]) (by simp [q,x]) base.1.symm
  refine ⟨H.1,?_⟩
  filter_upwards [H.2] with a ha
  have G := original_actual_quiet_z_source_field_and_mark ref hp a.1
  have B := original_quiet_z_launch_baseline ref hp a.1 G.2
  dsimp only at ha B ⊢
  refine ⟨ha.1,?_⟩
  rw [(original_actual_source_launch_derivatives n hn a.2 0 0 0 a.1).1.deriv]
  change zLaunchLinearRows c (j a) (originalQuietZHarmonicCauchyRate ref n a)=_
  have he := ha.2
  change zLaunchLinearRows c (j a) (originalQuietZHarmonicCauchyRate ref n a)=
    zLaunchLinearRows c (j a) ((j a).spatialRate 0)+![0,0,b a,q a] at he
  rw [B.2,zero_add] at he
  exact he

#print axioms original_actual_quiet_z_completed_rank
#print axioms original_actual_quiet_z_source_field_and_mark
#print axioms original_actual_quiet_z_harmonic_preparation
end SAQG.Sections.Gravity.MaterialGramConnection

