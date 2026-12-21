import Gravity.MaterialLiteralRankPerturbations

/-! The actual optical f-shift source line carries a genuine extra
coordinate: along an affine material direction its meridian first rate
is f'(x) dx+dh, with no alteration to B' or Z'. -/
open Set
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 800000

structure FShiftJet where
  t : ℝ
  x : ℝ
  z : ℝ
  y : ℝ
  h : ℝ

def fShiftLine (q v : FShiftJet) (s : ℝ) : FShiftJet :=
  ⟨q.t+s*v.t,q.x+s*v.x,q.z+s*v.z,q.y+s*v.y,q.h+s*v.h⟩

def literalFShiftPoint (p : ChartParameters) (q : FShiftJet) : MovingInput :=
  ((q.t,q.x,q.z,q.y),literalFShiftOffsets p q.h)

def fShiftQuadCoordinates (p : ChartParameters) (q : FShiftJet) : ℝ×ℝ×ℝ×ℝ :=
  (B p.S0 p.d q.x,f p.S0 p.d q.x+q.h,Z p.S0 p.d q.x,q.y)

def fShiftQuadRates (p : ChartParameters) (q v : FShiftJet) : ℝ×ℝ×ℝ×ℝ :=
  (v.x*B₁ p.S0 p.d q.x,v.x*f₁ p.S0 p.d q.x+v.h,v.x*Z₁ p.S0 p.d q.x,v.y)

theorem physical_f_shift_quad_first_rates (p : ChartParameters) (q v : FShiftJet)
    (R : ℝ) (hd : p.d≠0) (hR : 0<R) (hq : q.x∈Ioo (-R) R)
    (hB : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2) :
    HasDerivAt (fun s => fShiftQuadCoordinates p (fShiftLine q v s)) (fShiftQuadRates p q v) 0 := by
  have hx := quiet_native_affine_rate q.x v.x
  have hh := quiet_native_affine_rate q.h v.h
  have hy := quiet_native_affine_rate q.y v.y
  have hbx := (B_hasDeriv p.S0 p.d q.x (hB q.x hq)).scomp_of_eq 0 hx (by simp)
  have hfx := (f_hasDeriv p.S0 p.d q.x (hB q.x hq) hd).scomp_of_eq 0 hx (by simp)
  have hzx := (Z_hasDeriv p.S0 p.d R q.x hq hR hB).scomp_of_eq 0 hx (by simp)
  exact hbx.prodMk ((hfx.fun_add hh).prodMk (hzx.prodMk hy))

def fShiftCompactCoordinates (p : ChartParameters) (q : FShiftJet) : ℝ×ℝ×ℝ :=
  (q.y,(Z p.S0 p.d q.x-(f p.S0 p.d q.x+q.h))/Real.sqrt 2,
    q.z+p.b*((f p.S0 p.d q.x+q.h+Z p.S0 p.d q.x)/Real.sqrt 2)/p.a)

def fShiftCompactRates (p : ChartParameters) (q v : FShiftJet) : ℝ×ℝ×ℝ :=
  let w := fShiftQuadRates p q v
  (v.y,(w.2.2.1-w.2.1)/Real.sqrt 2,v.z+p.b*((w.2.1+w.2.2.1)/Real.sqrt 2)/p.a)

theorem physical_f_shift_compact_first_rates (p : ChartParameters) (q v : FShiftJet)
    (R : ℝ) (hd : p.d≠0) (hR : 0<R) (hq : q.x∈Ioo (-R) R)
    (hB : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2) :
    HasDerivAt (fun s => fShiftCompactCoordinates p (fShiftLine q v s)) (fShiftCompactRates p q v) 0 := by
  have h := physical_f_shift_quad_first_rates p q v R hd hR hq hB
  have hf : HasDerivAt (fun s => (fShiftQuadCoordinates p (fShiftLine q v s)).2.1)
      (fShiftQuadRates p q v).2.1 0 := by
    simpa using h.hasFDerivAt.snd.fst.hasDerivAt
  have hz : HasDerivAt (fun s => (fShiftQuadCoordinates p (fShiftLine q v s)).2.2.1)
      (fShiftQuadRates p q v).2.2.1 0 := by
    simpa using h.hasFDerivAt.snd.snd.fst.hasDerivAt
  have hy : HasDerivAt (fun s => (fShiftLine q v s).y) v.y 0 := quiet_native_affine_rate q.y v.y
  have hzc := (hz.fun_sub hf).div_const (Real.sqrt 2)
  have ha := (quiet_native_affine_rate q.z v.z).fun_add
    ((((hf.fun_add hz).div_const (Real.sqrt 2)).const_mul p.b).div_const p.a)
  exact hy.prodMk (hzc.prodMk ha)

theorem literal_f_shift_line_is_affine (p : ChartParameters) (q v : FShiftJet) (s : ℝ) :
    literalFShiftPoint p (fShiftLine q v s)=straight (literalFShiftPoint p q) (literalFShiftPoint p v) s := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;>
      simp [literalFShiftPoint,literalFShiftOffsets,fShiftLine,straight] <;> ring

#print axioms literal_f_shift_line_is_affine
#print axioms physical_f_shift_quad_first_rates
#print axioms physical_f_shift_compact_first_rates
end
end SAQG.Sections.Gravity.MaterialGramConnection

