import Gravity.MaterialLiteralFShiftCompact
import Gravity.MaterialLiteralFShiftLab
import Gravity.MaterialLiteralFShiftNorm
import Gravity.MaterialRaisedAcceleration

/-! Pullback of the genuine physical f-shift line and its mixed
normal/spatial entries, not an assigned six-row response. -/
open Set
open SAQG.Quantum.CompactReference
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1200000

def fShiftMeasuredVelocity (p : ChartParameters) (q v : FShiftJet) : Tangent :=
  targetVelocity (movingLaboratory p) (movingU p) (movingInv p)
      (literalFShiftPoint p v) (literalFShiftPoint p q)

def fShiftRateNormClosed (p : ChartParameters) (q v : FShiftJet) : ℝ :=
  -v.t^2+v.z^2+v.x^2+2*(f₁ p.S0 p.d q.x)*v.x*v.h+v.h^2+(S p.S0 q.x)^2*v.y^2

theorem actual_f_shift_quadratic_metric
    (p : ChartParameters) (q v : FShiftJet) (R : ℝ)
    (hκ : 0<p.κ) (hd : p.d≠0) (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
    (hA : p.a^2=p.κ*p.k^2*(1+Real.cos p.θ)) (hD : p.d^2=3*p.κ/2)
    (hR : 0<R) (hq : q.x∈Ioo (-R) R)
    (hT : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2 ∧ 0≤1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (literalFShiftPoint p q)) :
    targetPair p.κ (fShiftMeasuredVelocity p q v) (fShiftMeasuredVelocity p q v)=
      fShiftRateNormClosed p q v := by
  let k := fShiftCompactRates p q v
  let b := fShiftQuadRates p q v
  have hLab := literal_f_shift_lab_rate_actual p q v R hd hR hq (fun u hu => (hT u hu).1) hF.lab
  have hComp := actual_literal_f_shift_compact_norm p q v R hκ hd hR hq
    (fun u hu => (hT u hu).1) hF.compact
  change normSq p.κ (fShiftMeasuredVelocity p q v).2=
    (3*p.κ/2)*k.1^2+k.2.1^2+p.κ*p.k^2*(1+Real.cos p.θ)*k.2.2^2 at hComp
  change (fShiftMeasuredVelocity p q v).1=fShiftLabRate p q v at hLab
  unfold targetPair
  change laboratoryPair (fShiftMeasuredVelocity p q v).1 (fShiftMeasuredVelocity p q v).1+
    normSq p.κ (fShiftMeasuredVelocity p q v).2=_
  rw [hLab,literal_f_shift_lab_quadratic,hComp]
  have h := f_shift_source_norm_exact p q v ha hab hA hD (hT q.x hq).1 (hT q.x hq).2
  unfold fShiftRateNormClosed
  rw [←h]
  unfold fShiftSourceRateNorm fShiftTimeRate fShiftArcRate fShiftLongRate
  dsimp only [b,k]
  ring

def fShiftHeightDirection : FShiftJet := ⟨0,0,0,0,1⟩
def addFShiftJet (u v : FShiftJet) : FShiftJet :=
  ⟨u.t+v.t,u.x+v.x,u.z+v.z,u.y+v.y,u.h+v.h⟩

private theorem literal_f_shift_preserves_add (p : ChartParameters) (u v : FShiftJet) :
    literalFShiftPoint p (addFShiftJet u v)=literalFShiftPoint p u+literalFShiftPoint p v := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> simp [literalFShiftPoint,literalFShiftOffsets,addFShiftJet] <;> ring

theorem actual_f_shift_metric_pair
    (p : ChartParameters) (q u v : FShiftJet) (R : ℝ)
    (hκ : 0<p.κ) (hd : p.d≠0) (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
    (hA : p.a^2=p.κ*p.k^2*(1+Real.cos p.θ)) (hD : p.d^2=3*p.κ/2)
    (hR : 0<R) (hq : q.x∈Ioo (-R) R)
    (hT : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2 ∧ 0≤1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (literalFShiftPoint p q)) :
    targetPair p.κ (fShiftMeasuredVelocity p q u) (fShiftMeasuredVelocity p q v)=
      -u.t*v.t+u.z*v.z+u.x*v.x+(f₁ p.S0 p.d q.x)*(u.x*v.h+v.x*u.h)+u.h*v.h+
      (S p.S0 q.x)^2*u.y*v.y := by
  let U := fShiftMeasuredVelocity p q u
  let V := fShiftMeasuredVelocity p q v
  have H (a : FShiftJet) := actual_f_shift_quadratic_metric p q a R hκ hd ha hab hA hD hR hq hT hF
  have hAdd : fShiftMeasuredVelocity p q (addFShiftJet u v)=U+V := by
    unfold fShiftMeasuredVelocity
    rw [literal_f_shift_preserves_add,targetVelocity_add]
    rfl
  have hh := H (addFShiftJet u v)
  rw [hAdd,targetPair_add_left,targetPair_add_right,targetPair_add_right,targetPair_symm p.κ V U] at hh
  have hu : targetPair p.κ U U=fShiftRateNormClosed p q u := H u
  have hv : targetPair p.κ V V=fShiftRateNormClosed p q v := H v
  rw [hu,hv] at hh
  simp only [fShiftRateNormClosed,addFShiftJet] at hh
  change targetPair p.κ U V=_
  linear_combination hh/2

theorem actual_f_shift_cross_normal_metric
    (p : ChartParameters) (q v : FShiftJet) (R : ℝ)
    (hκ : 0<p.κ) (hd : p.d≠0) (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
    (hA : p.a^2=p.κ*p.k^2*(1+Real.cos p.θ)) (hD : p.d^2=3*p.κ/2)
    (hR : 0<R) (hq : q.x∈Ioo (-R) R)
    (hT : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2 ∧ 0≤1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (literalFShiftPoint p q)) :
    targetPair p.κ (fShiftMeasuredVelocity p q fShiftHeightDirection)
      (fShiftMeasuredVelocity p q v)= f₁ p.S0 p.d q.x*v.x+v.h := by
  let V := fShiftMeasuredVelocity p q v
  let N := fShiftMeasuredVelocity p q fShiftHeightDirection
  have H (u : FShiftJet) := actual_f_shift_quadratic_metric p q u R hκ hd ha hab hA hD hR hq hT hF
  have hAdd : fShiftMeasuredVelocity p q (addFShiftJet v fShiftHeightDirection)=V+N := by
    unfold fShiftMeasuredVelocity
    rw [literal_f_shift_preserves_add,targetVelocity_add]
    rfl
  have hh := H (addFShiftJet v fShiftHeightDirection)
  rw [hAdd,targetPair_add_left,targetPair_add_right,targetPair_add_right,targetPair_symm p.κ V N] at hh
  have hv : targetPair p.κ V V=fShiftRateNormClosed p q v := H v
  have hn : targetPair p.κ N N=fShiftRateNormClosed p q fShiftHeightDirection := H fShiftHeightDirection
  rw [hv,hn] at hh
  simp only [fShiftRateNormClosed,addFShiftJet,fShiftHeightDirection,add_zero] at hh
  change targetPair p.κ N V=_
  linarith only [hh]

#print axioms actual_f_shift_quadratic_metric
#print axioms actual_f_shift_metric_pair
#print axioms actual_f_shift_cross_normal_metric
end
end SAQG.Sections.Gravity.MaterialGramConnection

