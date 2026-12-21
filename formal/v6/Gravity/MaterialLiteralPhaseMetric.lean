import Gravity.MaterialLiteralPhaseCompact
import Gravity.MaterialLiteralFShiftMetric

/-! The genuine registered phase offset's full induced quadratic and pairing.
Its lab field is unaffected; the real compact angular and phase
rates supply exactly the phase-direction coefficient. -/
open Set Filter
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1500000

def phaseMeasuredVelocity (p : ChartParameters) (q v : FShiftJet) : Tangent :=
  targetVelocity (movingLaboratory p) (movingU p) (movingInv p) (quietPhasePoint p v) (quietPhasePoint p q)

private theorem phase_lab_equals_unshifted (p : ChartParameters) (q : FShiftJet) :
    movingLaboratory p (quietPhasePoint p q)=movingLaboratory p (literalFShiftPoint p (latitudeZero q)) := by
  have h : literalFShiftOffsets p 0=0 := by
    funext i
    fin_cases i <;> simp [literalFShiftOffsets]
  change movingLaboratory p ((q.t,q.x,q.z,q.y),literalPhaseOffsets q.h)=
    movingLaboratory p ((q.t,q.x,q.z,q.y),literalFShiftOffsets p 0)
  rw [h]
  simp [movingLaboratory,movingActualField,literalPhaseOffsets,tSource,arcSource,ct,cx,cy,cz]

private theorem latitude_zero_line (q v : FShiftJet) (s : ℝ) :
    latitudeZero (fShiftLine q v s)=fShiftLine (latitudeZero q) (latitudeZero v) s := by
  simp [latitudeZero,fShiftLine]

theorem phase_actual_lab_velocity
    (p : ChartParameters) (q v : FShiftJet)
    (hF : ∀ i, AnalyticAt ℝ (fun r => movingLaboratory p r i) (quietPhasePoint p q))
    (hQ : ∀ i, AnalyticAt ℝ (fun r => movingLaboratory p r i) (literalFShiftPoint p (latitudeZero q))) :
    (phaseMeasuredVelocity p q v).1=
      (fShiftMeasuredVelocity p (latitudeZero q) (latitudeZero v)).1 := by
  let Q := quietPhasePoint p q
  let V := quietPhasePoint p v
  let q0 := literalFShiftPoint p (latitudeZero q)
  let v0 := literalFShiftPoint p (latitudeZero v)
  funext i
  have h1 := (hF i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv Q V) (by simp [Q,straight])
  have h2 := (hQ i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv q0 v0) (by simp [q0,straight])
  have he : (fun s => movingLaboratory p (straight Q V s) i)=
      fun s => movingLaboratory p (straight q0 v0 s) i := by
    funext s
    change movingLaboratory p (straight (quietPhasePoint p q) (quietPhasePoint p v) s) i=
      movingLaboratory p (straight (literalFShiftPoint p (latitudeZero q))
        (literalFShiftPoint p (latitudeZero v)) s) i
    rw [←phase_line_is_affine,←literal_f_shift_line_is_affine,phase_lab_equals_unshifted,latitude_zero_line]
  change HasDerivAt (fun s => movingLaboratory p (straight Q V s) i)
    (fderiv ℝ (fun r => movingLaboratory p r i) Q V) 0 at h1
  rw [he] at h1
  exact h1.unique h2

def quietPhaseMetricQuad (p : ChartParameters) (q v : FShiftJet) : ℝ :=
    -v.t^2+v.z^2+v.x^2+(S p.S0 q.x)^2*v.y^2+
      p.κ*(1-Real.cos p.θ)*v.h^2

theorem actual_phase_quadratic_metric
    (p : ChartParameters) (q v : FShiftJet) (R : ℝ)
    (hκ : 0<p.κ) (hd : p.d≠0) (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
    (hA : p.a^2=p.κ*p.k^2*(1+Real.cos p.θ)) (hD : p.d^2=3*p.κ/2)
    (hR : 0<R) (hq : q.x∈Ioo (-R) R)
    (hT : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2 ∧ 0≤1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (quietPhasePoint p q))
    (hQ : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (literalFShiftPoint p (latitudeZero q))) :
    targetPair p.κ (phaseMeasuredVelocity p q v) (phaseMeasuredVelocity p q v)=
      quietPhaseMetricQuad p q v := by
  let q0 := latitudeZero q
  let v0 := latitudeZero v
  let V := phaseMeasuredVelocity p q v
  let W := fShiftMeasuredVelocity p q0 v0
  let k := fShiftCompactRates p q0 v0
  let C := laboratoryPair W.1 W.1
  have h0 := actual_f_shift_quadratic_metric p q0 v0 R hκ hd ha hab hA hD hR hq hT hQ
  have h0' := actual_literal_f_shift_compact_norm p q0 v0 R hκ hd hR hq
    (fun a ha' => (hT a ha').1) hQ.compact
  change normSq p.κ W.2=(3*p.κ/2)*k.1^2+k.2.1^2+p.κ*p.k^2*(1+Real.cos p.θ)*k.2.2^2 at h0'
  change C+normSq p.κ W.2=fShiftRateNormClosed p q0 v0 at h0
  rw [h0'] at h0
  have h1 := quiet_phase_actual_compact_norm p q v R hκ hd hR hq
    (fun a ha' => (hT a ha').1) hF.compact
  dsimp only at h1
  change normSq p.κ V.2=
      (3*p.κ/2)*k.1^2+k.2.1^2+p.κ*p.k^2*(1+Real.cos p.θ)*k.2.2^2+p.κ*(1-Real.cos p.θ)*v.h^2 at h1
  have h2 : V.1=W.1 := phase_actual_lab_velocity p q v hF.lab hQ.lab
  change laboratoryPair V.1 V.1+normSq p.κ V.2=quietPhaseMetricQuad p q v
  rw [h2,h1]
  change C+_ = _
  have h0b : C+((3*p.κ/2)*k.1^2+k.2.1^2+p.κ*p.k^2*(1+Real.cos p.θ)*k.2.2^2)=
      -v.t^2+v.z^2+v.x^2+(S p.S0 q.x)^2*v.y^2 := by
    simpa [fShiftRateNormClosed,q0,v0,latitudeZero] using h0
  unfold quietPhaseMetricQuad
  linear_combination h0b

private theorem actual_phase_offset_add (p : ChartParameters) (u v : FShiftJet) :
    quietPhasePoint p (addFShiftJet u v)=quietPhasePoint p u+quietPhasePoint p v := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> simp [quietPhasePoint,literalPhaseOffsets,addFShiftJet]

theorem actual_phase_gram_pair
    (p : ChartParameters) (q u v : FShiftJet) (R : ℝ)
    (hκ : 0<p.κ) (hd : p.d≠0) (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
    (hA : p.a^2=p.κ*p.k^2*(1+Real.cos p.θ)) (hD : p.d^2=3*p.κ/2)
    (hR : 0<R) (hq : q.x∈Ioo (-R) R)
    (hT : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2 ∧ 0≤1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (quietPhasePoint p q))
    (hQ : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (literalFShiftPoint p (latitudeZero q))) :
    targetPair p.κ (phaseMeasuredVelocity p q u) (phaseMeasuredVelocity p q v)=
      -u.t*v.t+u.z*v.z+u.x*v.x+(S p.S0 q.x)^2*u.y*v.y+
      p.κ*(1-Real.cos p.θ)*u.h*v.h := by
  let U := phaseMeasuredVelocity p q u
  let V := phaseMeasuredVelocity p q v
  have H (a : FShiftJet) := actual_phase_quadratic_metric p q a R hκ hd ha hab hA hD hR hq hT hF hQ
  have hAdd : phaseMeasuredVelocity p q (addFShiftJet u v)=U+V := by
    unfold phaseMeasuredVelocity
    rw [actual_phase_offset_add,targetVelocity_add]
    rfl
  have hh := H (addFShiftJet u v)
  rw [hAdd,targetPair_add_left,targetPair_add_right,targetPair_add_right,targetPair_symm p.κ V U] at hh
  have hu : targetPair p.κ U U=quietPhaseMetricQuad p q u := H u
  have hv : targetPair p.κ V V=quietPhaseMetricQuad p q v := H v
  rw [hu,hv] at hh
  simp only [quietPhaseMetricQuad,addFShiftJet] at hh
  change targetPair p.κ U V=_
  linear_combination hh/2

#print axioms phase_actual_lab_velocity
#print axioms actual_phase_quadratic_metric
#print axioms actual_phase_gram_pair
end
end SAQG.Sections.Gravity.MaterialGramConnection

