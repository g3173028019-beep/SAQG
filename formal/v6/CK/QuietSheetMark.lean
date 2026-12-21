import Gravity.MaterialQuietMarkRows
import Gravity.MaterialCKSpatialForcing
import Gravity.MaterialNativeLabTangents
/-! The literal zero-offset quiet sheet has the actual native mark
identically zero at every regular chart point, not only on the ring.
Differentiation supplies the true Q/remainder equation in either affine
spatial evolution direction with its actual P forcing. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialMovingPhase
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1450000

theorem actual_quiet_sheet_angular_norm (p : ChartParameters) (x : Spacetime) (hκ : 0<p.κ)
    (hA : AnalyticAt ℝ (movingU p) (x,0)) :
    Real.sqrt (normSq p.κ (lieRate (movingU p) (movingInv p) equatorAngleDirection (x,0)))=
      Real.sqrt (3*p.κ/2) := by
  let q : MovingInput:=(x,0)
  let y:=cy q
  let Z₀:=centralSource p q
  let z₀:=axialSource p q
  have hline : (fun t => movingU p (straight q equatorAngleDirection t)) =
      angularCompactField p.κ p.k y Z₀ z₀ p.θ 0 0 := by
    funext t
    rcases x with ⟨a,b,c,d⟩
    have he : straight q equatorAngleDirection t=(((a,b,c,d+t),0):MovingInput) := by
      simp [straight,q,equatorAngleDirection]
    rw [he]
    unfold movingU
    rw [zero_offsets_actual_compact]
    simp [angularCompactField,q,y,Z₀,z₀,cy,cx,cz,centralSource,axialSource]
  have hd := hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv q equatorAngleDirection) (by simp [straight,q])
  have hD0 : opVelocity (fun t => movingU p (straight q equatorAngleDirection t)) 0=
      fderiv ℝ (movingU p) q equatorAngleDirection := hd.deriv
  rw [hline] at hD0
  change Real.sqrt (normSq p.κ (movingInv p q*fderiv ℝ (movingU p) q equatorAngleDirection))=_
  rw [←hD0]
  have hi : movingInv p q=movingCompactInv p.κ p.k y 0 Z₀ z₀ p.θ 0 := by
    have hR : offOffset q=0 := by simp [q,offOffset]
    unfold movingInv
    rw [hR]
    simp [q,y,Z₀,z₀,cy]
  rw [hi]
  simpa [rotatingLength,baseNormSq] using actual_native_angular_length p.κ p.k y Z₀ z₀ p.θ 0 0 hκ

theorem actual_quiet_sheet_mark_zero (p : ChartParameters) (x : Spacetime)
    (hκ : 0<p.κ) (ha : p.a≠0) (hab : p.a^2+p.b^2=1) (hd : 0<p.d) (hn : p.d^2=3*p.κ/2)
    (hA : AnalyticAt ℝ (movingU p) (x,0)) :
    movingActualMark p ((x,0),equatorAngleDirection)=0 := by
  unfold movingActualMark actualJetMark
  dsimp only
  rw [actual_azimuth_derivative,actual_quiet_sheet_angular_norm p x hκ hA,←hn,Real.sqrt_sq hd.le,
    actual_source_height_reduced p (x,0) ha hab]
  have H : heightOffset p (x,0)=0 := by simp [heightOffset]
  rw [H,add_zero]
  have E : cy equatorAngleDirection+equatorAngleDirection.2 4=1 := by simp [cy,equatorAngleDirection]
  rw [E]
  simp only [movingRadius,Pi.zero_apply,add_zero]
  change (B p.S0 p.d (cx (x,0)))^2*1/2-(B p.S0 p.d 0)^2/2-f p.S0 p.d (cx (x,0))*p.d=0
  unfold f
  field_simp
  ring

#print axioms actual_quiet_sheet_angular_norm
#print axioms actual_quiet_sheet_mark_zero
end
end SAQG.Sections.Gravity.MaterialGramConnection
