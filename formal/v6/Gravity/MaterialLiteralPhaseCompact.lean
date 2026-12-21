import Gravity.MaterialLiteralPhaseFirstJet
import Gravity.MaterialLiteralLatitudeCompact

/-! Literal offset12 is the registered phase, with the actual derivative
of a nonlinear quiet source line. The native normalized phase can be
treated as this same coordinate rescaled. -/
open Matrix Set
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1350000

def literalPhaseOffsets (h : ℝ) : FieldOffsets := ![0,0,0,0,0,0,0,0,0,0,0,0,h]

def quietPhasePoint (p : ChartParameters) (q : FShiftJet) : MovingInput :=
  ((q.t,q.x,q.z,q.y),literalPhaseOffsets q.h)

theorem phase_line_is_affine (p : ChartParameters) (q v : FShiftJet) (s : ℝ) :
    quietPhasePoint p (fShiftLine q v s)=straight (quietPhasePoint p q) (quietPhasePoint p v) s := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> simp [quietPhasePoint,literalPhaseOffsets,fShiftLine,straight]

theorem quiet_phase_actual_reference_operator (p : ChartParameters) (q : FShiftJet) :
    let j := fShiftCompactCoordinates p (latitudeZero q)
    movingU p (quietPhasePoint p q)=referenceCompact p.κ p.k j.1 j.2.1 j.2.2 p.θ q.h := by
  simp [movingU,movingActualField,movingRegisteredCompact,referenceCompact,quietPhasePoint,literalPhaseOffsets,
    fShiftCompactCoordinates,latitudeZero,cy,cx,cz,centralSource,axialSource,offOffset]

private theorem quiet_phase_true_inverse (p : ChartParameters) (q : FShiftJet) :
    let j := fShiftCompactCoordinates p (latitudeZero q)
    movingInv p (quietPhasePoint p q)=
      GInv (p.k*j.2.2+q.h) p.θ (p.k*j.2.2-q.h)*E (T0 p.κ) (-j.2.1)*P0Inverse j.1 := by
  simp [movingInv,movingCompactInv,quietPhasePoint,literalPhaseOffsets,offOffset,E,Matrix.mul_assoc,
    fShiftCompactCoordinates,latitudeZero,cy,cx,cz,centralSource,axialSource]

private theorem phase_norm_cycle (κ : ℝ) (A B : M3) : normSq κ (A*B)=normSq κ (B*A) := by
  unfold normSq pair
  rw [show (A*B)*(A*B)=A*(B*(A*B)) by simp [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm A (B*(A*B))]
  congr 2
  simp only [Matrix.mul_assoc]

theorem quiet_phase_actual_compact_norm
    (p : ChartParameters) (q v : FShiftJet) (R : ℝ)
    (hκ : 0<p.κ) (hd : p.d≠0) (hR : 0<R) (hq : q.x∈Ioo (-R) R)
    (hB : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2)
    (hF : AnalyticAt ℝ (movingU p) (quietPhasePoint p q)) :
    let k := fShiftCompactRates p (latitudeZero q) (latitudeZero v)
    normSq p.κ (lieRate (movingU p) (movingInv p) (quietPhasePoint p v) (quietPhasePoint p q))=
      (3*p.κ/2)*k.1^2+k.2.1^2+p.κ*p.k^2*(1+Real.cos p.θ)*k.2.2^2+
      p.κ*(1-Real.cos p.θ)*v.h^2 := by
  dsimp only
  let j := fShiftCompactCoordinates p (latitudeZero q)
  let k := fShiftCompactRates p (latitudeZero q) (latitudeZero v)
  let Q := quietPhasePoint p q
  let V := quietPhasePoint p v
  let W (s : ℝ) := fShiftCompactCoordinates p (fShiftLine (latitudeZero q) (latitudeZero v) s)
  let Χ (s : ℝ) := (fShiftLine q v s).h
  let L (s : ℝ) := referenceCompact p.κ p.k (W s).1 (W s).2.1 (W s).2.2 p.θ (Χ s)
  have hW : HasDerivAt W k 0 :=
    physical_f_shift_compact_first_rates p (latitudeZero q) (latitudeZero v) R hd hR hq hB
  have h1 : HasDerivAt (fun s => (W s).1) k.1 0 := by simpa using hW.hasFDerivAt.fst.hasDerivAt
  have h2 : HasDerivAt (fun s => (W s).2.1) k.2.1 0 := by simpa using hW.hasFDerivAt.snd.fst.hasDerivAt
  have h3 : HasDerivAt (fun s => (W s).2.2) k.2.2 0 := by simpa using hW.hasFDerivAt.snd.snd.hasDerivAt
  have hΧ : HasDerivAt Χ v.h 0 := quiet_native_affine_rate q.h v.h
  have hw0 : W 0=j := by simp [W,j,fShiftLine,latitudeZero]
  have hΧ0 : Χ 0=q.h := by simp [Χ,fShiftLine]
  have hM := exact_nonlinear_phase_first_jet_metric p.κ p.k hκ
    (fun s => (W s).1) (fun s => (W s).2.1) (fun s => (W s).2.2) (fun _ => p.θ) Χ
    k.1 k.2.1 k.2.2 0 v.h h1 h2 h3 (hasDerivAt_const 0 p.θ) hΧ
  dsimp only at hM
  change normSq p.κ (referenceRotatedLeft p.κ p.k (W 0).1 (W 0).2.1 (W 0).2.2
    p.θ (Χ 0) (opVelocity L 0))=_ at hM
  rw [hw0,hΧ0] at hM
  have hpath : (fun s => movingU p (straight Q V s))=L := by
    funext s
    rw [←phase_line_is_affine p q v,quiet_phase_actual_reference_operator]
    have he : latitudeZero (fShiftLine q v s)=fShiftLine (latitudeZero q) (latitudeZero v) s := by
      simp [latitudeZero,fShiftLine]
    dsimp only [L,W,Χ]
    rw [he]
  have hdU := hF.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv Q V) (by simp [Q,straight])
  have hD : opVelocity (fun s => movingU p (straight Q V s)) 0=fderiv ℝ (movingU p) Q V := hdU.deriv
  rw [hpath] at hD
  change normSq p.κ (movingInv p Q*fderiv ℝ (movingU p) Q V)=_
  have hI := quiet_phase_true_inverse p q
  dsimp only at hI
  rw [←hD,hI]
  have hE : normSq p.κ
      (GInv (p.k*j.2.2+q.h) p.θ (p.k*j.2.2-q.h)*E (T0 p.κ) (-j.2.1)*P0Inverse j.1*opVelocity L 0)=
    normSq p.κ (referenceRotatedLeft p.κ p.k j.1 j.2.1 j.2.2 p.θ q.h (opVelocity L 0)) := by
    unfold referenceRotatedLeft
    have h := phase_norm_cycle p.κ (GInv (p.k*j.2.2+q.h) p.θ (p.k*j.2.2-q.h))
      (E (T0 p.κ) (-j.2.1)*P0Inverse j.1*opVelocity L 0)
    simpa only [Matrix.mul_assoc] using h
  rw [hE]
  simpa using hM

#print axioms quiet_phase_actual_reference_operator
#print axioms quiet_phase_actual_compact_norm
end
end SAQG.Sections.Gravity.MaterialGramConnection

