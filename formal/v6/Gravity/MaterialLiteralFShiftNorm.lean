import Gravity.MaterialLiteralFShiftRates
import Gravity.MaterialLiteralBlockFirstJet

/-! The exact augmented f-shift rate quadratic after combining the
same Cartesian and compact source first jets. Both the unit-speed
constraint and the source optical/compact identification enter. -/
open Set
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
noncomputable section
set_option maxHeartbeats 950000

def fShiftSourceRateNorm (p : ChartParameters) (q v : FShiftJet) : ℝ :=
  let w := fShiftQuadRates p q v
  let k := fShiftCompactRates p q v
  let L := p.b*v.z-p.a*((w.2.1+w.2.2.1)/Real.sqrt 2)
  let T := Real.cosh p.η*v.t+Real.sinh p.η*L
  let A := Real.sinh p.η*v.t+Real.cosh p.η*L
  (-(T^2))+A^2+w.1^2+(B p.S0 p.d q.x*v.y)^2+
    (3*p.κ/2)*k.1^2+k.2.1^2+p.κ*p.k^2*(1+Real.cos p.θ)*k.2.2^2

theorem f_shift_source_norm_exact (p : ChartParameters) (q v : FShiftJet)
    (ha : p.a≠0) (hab : p.a^2+p.b^2=1) (hA : p.a^2=p.κ*p.k^2*(1+Real.cos p.θ))
    (hD : p.d^2=3*p.κ/2)
    (hB : 0<S p.S0 q.x^2-p.d^2)
    (hZ : 0≤1-(B₁ p.S0 p.d q.x)^2-(f₁ p.S0 p.d q.x)^2) :
    fShiftSourceRateNorm p q v =
      -v.t^2+v.z^2+v.x^2+2*(f₁ p.S0 p.d q.x)*v.x*v.h+v.h^2+(S p.S0 q.x)^2*v.y^2 := by
  let s := Real.sqrt 2
  let bp := B₁ p.S0 p.d q.x
  let fp := f₁ p.S0 p.d q.x
  let zp := Z₁ p.S0 p.d q.x
  let Fs := (v.x*fp+v.h+v.x*zp)/s
  let Zc := (v.x*zp-(v.x*fp+v.h))/s
  let L := p.b*v.z-p.a*Fs
  let T := Real.cosh p.η*v.t+Real.sinh p.η*L
  let ellRate := Real.sinh p.η*v.t+Real.cosh p.η*L
  have hs : s≠0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hss : s^2=2 := Real.sq_sqrt (by norm_num)
  have hb2 : (B p.S0 p.d q.x)^2=(S p.S0 q.x)^2-p.d^2 := Real.sq_sqrt hB.le
  have hz2 : zp^2=1-bp^2-fp^2 := Real.sq_sqrt hZ
  have hBoost : -T^2+ellRate^2= -v.t^2+L^2 := by
    dsimp [T,ellRate]
    linear_combination (L^2-v.t^2)*Real.cosh_sq_sub_sinh_sq p.η
  have hMix : L^2+(p.a*v.z+p.b*Fs)^2=v.z^2+Fs^2 := by
    dsimp [L]
    linear_combination (v.z^2+Fs^2)*hab
  have hScaled : p.a^2*(v.z+p.b*Fs/p.a)^2=(p.a*v.z+p.b*Fs)^2 := by
    field_simp [ha] <;> ring
  have hHalf : Fs^2+Zc^2=(v.x*fp+v.h)^2+(v.x*zp)^2 := by
    dsimp [Fs,Zc]
    field_simp [hs]
    linear_combination -((v.x*fp+v.h)^2+(v.x*zp)^2)*hss
  change -T^2+ellRate^2+(v.x*bp)^2+(B p.S0 p.d q.x*v.y)^2+
    (3*p.κ/2)*v.y^2+Zc^2+p.κ*p.k^2*(1+Real.cos p.θ)*(v.z+p.b*Fs/p.a)^2 = _
  rw [← hA,← hD,hScaled]
  linear_combination hBoost+hMix+hHalf+v.y^2*hb2+v.x^2*hz2

#print axioms f_shift_source_norm_exact
end
end SAQG.Sections.Gravity.MaterialGramConnection

