import Gravity.MaterialQuietOffsetGram
import Gravity.MaterialMovingPhase

/-! Literal equatorial registration P in the same actual thirteen
offset-column chart as the quiet Gram determinant. -/

open Matrix Set Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialMovingPhase
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1300000

def equatorPoint (y : ℝ) : MovingInput := ((0,0,0,y),0)
def equatorAngleDirection : MovingInput := ((0,0,0,1),0)
def equatorAngularJet (y : ℝ) : MovingInput×MovingInput :=
  (equatorPoint y,equatorAngleDirection)

private theorem line_deriv (q u : MovingInput) : HasDerivAt (straight q u) u 0 := by
  have h := ((hasDerivAt_id (0:ℝ)).smul_const u).const_add q
  change HasDerivAt (straight q u) (1 • u) 0 at h
  simpa only [one_smul] using h

theorem equator_angular_norm (p : ChartParameters) (y : ℝ) (hκ : 0<p.κ)
    (hA : AnalyticAt ℝ (movingU p) (equatorPoint y)) :
    Real.sqrt (normSq p.κ (lieRate (movingU p) (movingInv p) equatorAngleDirection (equatorPoint y)))=
      Real.sqrt (3*p.κ/2) := by
  let q := equatorPoint y
  let Z₀ := centralSource p q
  let z₀ := axialSource p q
  have hline : (fun t => movingU p (straight q equatorAngleDirection t)) =
      angularCompactField p.κ p.k y Z₀ z₀ p.θ 0 0 := by
    funext t
    have he : straight q equatorAngleDirection t=equatorPoint (y+t) := by
      simp [straight,q,equatorPoint,equatorAngleDirection]
    rw [he]
    unfold movingU equatorPoint
    rw [zero_offsets_actual_compact]
    simp [angularCompactField, q,Z₀,z₀,cy,cx,cz,centralSource,axialSource,equatorPoint]
  have hd := hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_deriv q equatorAngleDirection) (by simp [straight,q])
  have hD0 : opVelocity (fun t => movingU p (straight q equatorAngleDirection t)) 0=
      fderiv ℝ (movingU p) q equatorAngleDirection := hd.deriv
  rw [hline] at hD0
  change Real.sqrt (normSq p.κ (movingInv p q*fderiv ℝ (movingU p) q equatorAngleDirection))=_
  rw [←hD0]
  have hi : movingInv p q=movingCompactInv p.κ p.k y 0 Z₀ z₀ p.θ 0 := by
    have hR : offOffset q=0 := by simp [q,equatorPoint,offOffset]
    unfold movingInv
    rw [hR]
    simp [q,Z₀,z₀,equatorPoint,cy]
  rw [hi]
  simpa [rotatingLength,baseNormSq] using actual_native_angular_length p.κ p.k y Z₀ z₀ p.θ 0 0 hκ

private def phaseCLM : MovingInput →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ×ℝ)).comp
        (ContinuousLinearMap.fst ℝ Spacetime FieldOffsets)))+
  ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 13=>ℝ) 4).comp
    (ContinuousLinearMap.snd ℝ Spacetime FieldOffsets))

theorem actual_azimuth_derivative (q v : MovingInput) :
    fderiv ℝ movingAzimuth q v=cy v+v.2 4 := by
  have he : movingAzimuth = phaseCLM := rfl
  rw [he,phaseCLM.fderiv]
  rfl

theorem equator_literal_moving_height_zero (p : ChartParameters) (y : ℝ)
    (ha : p.a≠0) (hab : p.a^2+p.b^2=1) :
    literalMovingHeight p (equatorPoint y)=0 := by
  rw [actual_source_height_reduced p (equatorPoint y) ha hab]
  simp [equatorPoint,cx,f,heightOffset]

theorem actual_quiet_offset_P (p : ChartParameters) (y : ℝ) (v : FieldOffsets)
    (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
    (hM : AnalyticAt ℝ (movingActualMark p) (equatorAngularJet y)) :
    covectorP (movingActualMark p) (equatorAngularJet y) (offsetDirection v)=
      (B p.S0 p.d 0)^2/2*(v 4) := by
  let q := equatorPoint y
  let u : MovingInput := equatorAngleDirection
  let e : MovingInput := offsetDirection v
  have hP : HasDerivAt (fun t : ℝ => (q,u+t • e)) (0,e) 0 := by
    exact (hasDerivAt_const 0 q).prodMk
      (((hasDerivAt_id (0:ℝ)).smul_const e).const_add u |>.congr_deriv (one_smul ℝ e))
  have hMd := hM.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hP
    (by simp [equatorAngularJet,q,u])
  have hMeq : (fun t : ℝ => movingActualMark p (q,u+t • e)) =
      fun t => (B p.S0 p.d 0)^2*(1+t*v 4)/2-(B p.S0 p.d 0)^2/2 := by
    funext t
    unfold movingActualMark actualJetMark
    dsimp only
    rw [actual_azimuth_derivative,show literalMovingHeight p q=0 from
      equator_literal_moving_height_zero p y ha hab]
    simp [movingRadius,cx,cy,q,u,e,equatorPoint,equatorAngleDirection,offsetDirection]
  have hl := ((((hasDerivAt_id (0:ℝ)).mul_const (v 4)).const_add 1).const_mul
    ((B p.S0 p.d 0)^2)).div_const 2 |>.sub_const ((B p.S0 p.d 0)^2/2)
  change HasDerivAt (fun t : ℝ=> (B p.S0 p.d 0)^2*(1+t*v 4)/2-(B p.S0 p.d 0)^2/2) _ 0 at hl
  rw [←hMeq] at hl
  have he := hMd.unique hl
  change covectorP (movingActualMark p) (equatorAngularJet y) (offsetDirection v)=_ at he
  rw [he]
  ring

#print axioms equator_angular_norm
#print axioms actual_azimuth_derivative
#print axioms actual_quiet_offset_P

end
end SAQG.Sections.Gravity.MaterialGramConnection

