import S09Preparation
import S09History
import S09Harmonic

/-! On the quiet sheet the rotated-field launch supplies every datum in
Launch, including all mixed first derivatives and zero width conditions.
The final theorem reads the acceleration as twice the actual arc rotation.
-/
namespace SAQG.Sections.Gravity.MaterialGramConnection.S09
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

open SAQG.Quantum.MaterialExtrinsic (skewTraceless)
open SAQG.Quantum.MaterialRankClosure (Reference)

structure Preparation (p : ChartParameters) where
  x : Spacetime
  s : Fin 3 → MI
  Y : MI → Tangent
  a0 : p.a ≠ 0
  norm : p.a^2+p.b^2=1
  hF : field p (x,0)
  phase : AnalyticAt ℝ (actualCircularArcPhase p) (x,0)
  hD : (offsetDecodedMatrix p (x,0)).det ≠ 0
  quietSpace : ∀ i, (s i).2=0
  analytic : AnalyticTangent Y (x,0)
  body : ∀ᶠ z in 𝓝 ((x,0):MI), skewTraceless (Y z).2
  normal : ∀ᶠ z in 𝓝 x, targetPair p.κ (Y (z,0)) (N p (z,0)) = 0

namespace Preparation
variable {p : ChartParameters} (c : Preparation p)
abbrev q := ((c.x,0):MI)

theorem dec : c.Y =ᶠ[𝓝 c.q] fun z => vel p z (lift p c.Y z) := by
  filter_upwards [c.hF.eventually,actual_decoded_matrix_unit_near p c.q c.hF c.hD,c.body] with z h D b
  exact (lift_decodes p c.Y z h D b).symm

theorem width_jet (i : Fin 3) :
    (lift p c.Y c.q).2 2 = 0 ∧ (fderiv ℝ (lift p c.Y) c.q (c.s i)).2 2 = 0 := by
  have I : Tendsto (fun z : Spacetime => ((z,0):MI)) (𝓝 c.x) (𝓝 c.q) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  apply width_free_spatial_jet p c.x (c.s i) _ (c.quietSpace i)
    (lift_analytic p _ _ c.hF c.hD c.analytic).differentiableAt c.phase
  filter_upwards [I.eventually c.dec,c.normal] with z d h
  exact (congrArg (fun w => targetPair p.κ w (N p (z,0))) d.symm).trans h

theorem zero_at (x : MI) : nativeVelocity p c.Y (0,x) = T := by
  simp [nativeVelocity,actualMaterialLaunchLapse]

def data : Launch p where
  x := c.x
  s := c.s
  v := fun e => nativeVelocity p c.Y (e,c.q)
  m := fun i => spatialRate (nativeVelocity p c.Y) c.q (c.s i)
  d := lift p c.Y c.q
  dm := fun i => fderiv ℝ (lift p c.Y) c.q (c.s i)
  a0 := c.a0
  norm := c.norm
  hF := c.hF
  phase := c.phase
  quietSpace := c.quietSpace
  v0 := c.zero_at c.q
  m0 := by
    intro i
    unfold spatialRate
    simp only [c.zero_at,fderiv_fun_const]
    rfl
  dv := launch_deriv p c.Y c.q
  dmi := fun i => deriv_spatial _ _ (c.s i) _ (launch_analytic p _ _ c.hF c.hD c.analytic)
    (launch_deriv p c.Y)
  dW := (c.width_jet 0).1
  dmW := fun i => (c.width_jet i).2

theorem analytic_data : AnalyticCKJetAt c.data.jet 0 := by
  have h := launch_analytic p _ _ c.hF c.hD c.analytic
  refine ⟨analyticAt_const,?_,fun _ => analyticAt_const,fun _ _ => analyticAt_const,?_⟩
  · exact AnalyticAt.comp (f:=fun e : ℝ => (e,c.q)) h (analyticAt_id.prod analyticAt_const)
  · exact fun i => analytic_spatial _ _ (c.s i) h

theorem realizes (e : ℝ) :
    c.data.V e = actualMaterialLaunchVelocity p.κ e (X₀ p c.q) (c.Y c.q) :=
  launch_decodes p _ _ c.hF c.hD c.body.self_of_nhds e

theorem mixed_actual (i : Fin 3) :
    c.data.M' i = covariant (movingU p) (movingInv p) c.Y (c.s i) c.q :=
  (c.data.mixed_derivative (lift p c.Y)
    (lift_analytic p _ _ c.hF c.hD c.analytic).differentiableAt rfl (fun _ => rfl) c.Y c.dec i).symm

theorem normal_ring (y : ℝ) (hr : c.q = temporalQuietRing 0 y) :
    N p c.q = temporalQuietWidth ∧ τ p c.q = ((![0,0,1,0,0],0):Tangent) := by
  rw [hr]
  unfold N τ actualCircularWidthNormal actualCircularArcTangent actualCircularArcPhase
  rw [actual_quiet_arc_phase_on_time_line]
  simp [temporalQuietWidth,temporalQuietRing]

theorem actual_arc_coefficient (y : ℝ) (hr : c.q = temporalQuietRing 0 y) :
    c.data.a = (c.Y c.q).1 2 := by
  have a := (arc_velocity p c.q c.phase (lift p c.Y c.q)).2
  rw [←c.dec.eq_of_nhds,(c.normal_ring y hr).2] at a
  have R0 : R c.q = 1 := by simp [R,literalQuietArcRadius]
  rw [R0,one_mul] at a
  change phaseRate p c.q (lift p c.Y c.q) = _
  rw [←a]
  simp [targetPair,laboratoryPair,pair]

/-- §9, 2728–2733. Equality of the derivative of the full solved
undriven acceleration and twice the derivative of the transported
physical launch. Both sides are actual functions. -/
theorem solved_is_rotating (r : Reference) (y : ℝ)
    (hr : c.q = temporalQuietRing 0 y)
    (hM : AnalyticAt ℝ (movingActualMark p) (c.q,c.s 2))
    (hd : (analyticCKMatrix p (c.data.jet 0) (quietPhysicalSeed r 2 y)).det ≠ 0) :
    HasDerivAt
      (fun e => solvedPhysicalTemporalAcceleration p (c.data.jet e) quiet (quietPhysicalSeed r 2 y))
      ((2:ℝ) • deriv (temporalQuietArcTransport p y (c.Y c.q)) 0) 0 := by
  have hw := c.normal.self_of_nhds
  have N₀ := (c.normal_ring y hr).1
  have Yw : targetPair p.κ (c.Y c.q) temporalQuietWidth=0 := by rw [←N₀]; exact hw
  have W : targetPair p.κ (N p c.data.q) (quietPhysicalSeed r 2 y)=0 := by
    change targetPair p.κ (N p c.q) _=0
    rw [hr]; exact quiet_completion p r y
  have H := (c.data.undriven _ W c.hD c.analytic_data hM hd).2
  rw [(actual_quiet_arc_width_derivative p y _ Yw).deriv,smul_smul,
    show (2:ℝ)*(-(Real.sinh p.η*(c.Y c.q).1 2))= -(2*Real.sinh p.η*c.data.a) by
      rw [c.actual_arc_coefficient y hr]; ring, ←N₀]
  exact H

#print axioms data
#print axioms analytic_data
#print axioms realizes
#print axioms mixed_actual
#print axioms solved_is_rotating
end Preparation
end
end SAQG.Sections.Gravity.MaterialGramConnection.S09
