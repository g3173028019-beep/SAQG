import Gravity.MaterialCKQuietZLaunchSolve
import Gravity.MaterialCKQuietReferenceFill
import Gravity.MaterialCKQuietAxialLaunchMark
import Gravity.MaterialGramFieldChart
import CK.QuietSheetStaticReadings

/-! Source §9 equatorial axial launch. The zero g_zy and yy compatibility
row are evaluated on the same live quiet metric, not supplied as
new scalar launch data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Matrix Filter Set
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialSpatialRank (equator_values)
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference (S B₁ f₁ meridian_tube_exists)
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticMeridian

attribute [local irreducible] movingLaboratory movingU movingInv

private theorem quiet_z_scalar_partial_of_const {G : MovingInput→ℝ} {q v : MovingInput} {c : ℝ}
    (D : DifferentiableAt ℝ G q) (eq : ∀ s, G (straight q v s)=c) :
    scalarPartial G v q=0 := by
  have h := D.hasFDerivAt.comp_hasDerivAt_of_eq 0 (quiet_native_straight_deriv q v)
    (by simp [straight])
  change HasDerivAt (fun s=>G (straight q v s)) (scalarPartial G v q) 0 at h
  exact h.unique ((hasDerivAt_const 0 c).congr_of_eventuallyEq (Eventually.of_forall eq))

theorem original_quiet_z_launch_geometric_baseline (ref : Reference) (hp : SourceRange ref) (y : ℝ) :
    let c := physicalQuietParams ref ref.η
    let j := chosenQuietCompletionJet y
    let Z := actualChartVelocity c j.point (j.spatialRate 0)
    targetPair c.κ Z Z=1 ∧
      targetPair c.κ Z (actualChartVelocity c j.point (j.spatialRate 2))=0 ∧
      2*targetPair c.κ Z (actualLowerSpatial c j 2 2)=0 := by
  intro c j Z
  let q : MovingInput := (materialRingPoint y,0)
  let u := nativeQuietDirection 0 1 0 0
  let v := nativeQuietDirection 0 0 0 1
  let M := inducedGram c.κ (movingLaboratory c) (movingU c) (movingInv c)
  obtain ⟨R,hR,hTube⟩ := meridian_tube_exists ref.S0 ref.d hp.radius
  have hR0 : (0:ℝ)∈Ioo (-R) R := ⟨neg_lt_zero.mpr hR,hR⟩
  have hRad : 0≤1-(B₁ c.S0 c.d 0)^2-(f₁ c.S0 c.d 0)^2 := by
    obtain ⟨_,E,F,_⟩ := equator_values c.S0 c.d
    rw [E,F]; norm_num
  have hf (z t : ℝ) : AnalyticFieldAt (movingLaboratory c) (movingU c) (movingInv c)
      ((0,0,z,t),0) :=
    actual_moving_full_target_analytic c (moving_actual_field_analytic c R hR hp.dpos.ne' hTube _ hR0)
  have H (i k : Fin 3) (z t : ℝ) :
      M (quietSpatialDirection i) (quietSpatialDirection k) ((0,0,z,t),0)=
        quietStaticSpatialComponent c i k (0,0,z,t) :=
    actual_quiet_sheet_static_spatial_components c 0 0 z t R i k hp.κpos hp.dpos.ne'
      hp.apos.ne' hp.compact_axial hp.compact_radius hp.mix hR hR0
      (fun x hx=>(hTube x hx).1) hRad (hf z t)
  have g00 (z t : ℝ) : M u u ((0,0,z,t),0)=1 := by
    have E := H 0 0 z t
    simpa [quietStaticSpatialComponent,u,v,quietSpatialDirection] using E
  have g02 (z t : ℝ) : M u v ((0,0,z,t),0)=0 := by
    have E := H 0 2 z t
    simpa [quietStaticSpatialComponent,u,v,quietSpatialDirection] using E
  have g22 (z t : ℝ) : M v v ((0,0,z,t),0)=(S c.S0 0)^2 := by
    have E := H 2 2 z t
    simpa [quietStaticSpatialComponent,u,v,quietSpatialDirection] using E
  have hF : AnalyticFieldAt (movingLaboratory c) (movingU c) (movingInv c) q := hf 0 y
  have hAn (a b : MovingInput) : AnalyticAt ℝ (M a b) q :=
    targetPair_analytic c.κ (targetVelocity_analytic hF.lab hF.compact hF.inverse a)
      (targetVelocity_analytic hF.lab hF.compact hF.inverse b)
  have vy (r : ℝ) : straight q v r=((0,0,0,y+r),0) := by
    simp [q,v,quiet_native_straight_at_ring]
  have uz (r : ℝ) : straight q u r=((0,0,r,y),0) := by
    simp [q,u,quiet_native_straight_at_ring]
  have P := quiet_z_scalar_partial_of_const (hAn u v).differentiableAt (fun r=>by rw [vy]; exact g02 0 (y+r))
  have Q := quiet_z_scalar_partial_of_const (hAn v v).differentiableAt (fun r=>by rw [uz]; exact g22 r y)
  have K := initial_spatial_Gram_rows c.κ hF u v v
  change _=scalarPartial (M u v) v q+scalarPartial (M u v) v q-scalarPartial (M v v) u q at K
  rw [P,Q] at K
  simp only [add_zero,sub_zero] at K
  refine ⟨g00 0 y,g02 0 y,?_⟩
  have zero : actualChartVelocity c q 0=0 := by
    unfold actualChartVelocity
    apply Prod.ext
    · funext i; exact map_zero _
    · change movingInv c q*fderiv ℝ (movingU c) q 0=0
      rw [map_zero,Matrix.mul_zero]
  change 2*targetPair c.κ (actualChartVelocity c q u)
    (actualChartVelocity c q 0+secondForm (movingLaboratory c) (movingU c) (movingInv c) v v q)=0
  rw [zero,zero_add]
  exact K

theorem original_quiet_z_launch_baseline (ref : Reference) (hp : SourceRange ref) (y : ℝ)
    (hM : let c := physicalQuietParams ref ref.η; let j := chosenQuietCompletionJet y
      AnalyticAt ℝ (movingActualMark c) (j.point,j.spatialRate 2)) :
    let c := physicalQuietParams ref ref.η
    let j := chosenQuietCompletionJet y
    let Z := actualChartVelocity c j.point (j.spatialRate 0)
    targetPair c.κ Z Z=1 ∧ zLaunchLinearRows c j (j.spatialRate 0)=0 := by
  intro c j Z
  obtain ⟨norm,zy,YY⟩ := original_quiet_z_launch_geometric_baseline ref hp y
  have mark := original_actual_quiet_axial_velocity_mark_rows_vanish c 0 0 y
    hp.apos.ne' hp.mix hM j.sRate (j.mixedSecond 2)
  refine ⟨norm,?_⟩
  rw [original_z_launch_linear_rows_literal,zy,YY]
  have mP : covectorP (movingActualMark c) (j.point,j.spatialRate 2) (j.spatialRate 0)=0 := mark.1
  have mQ : localJetQ (movingActualMark c) j.angular (j.spatialRate 0)=0 := mark.2
  rw [mP,mQ]
  funext i
  fin_cases i <;> rfl

#print axioms original_quiet_z_launch_geometric_baseline
#print axioms original_quiet_z_launch_baseline
end SAQG.Sections.Gravity.MaterialGramConnection

