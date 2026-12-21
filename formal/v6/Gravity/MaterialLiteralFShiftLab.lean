import Gravity.MaterialLiteralFShiftRates

/-! Actual Cartesian laboratory first jets of the physical f-shift
path in the original chart and their exact Lorentz quadratic. -/
open Set
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1350000

def fShiftLongZero (p : ChartParameters) (q : FShiftJet) : ℝ :=
  p.b*q.z-p.a*((f p.S0 p.d q.x+q.h+Z p.S0 p.d q.x)/Real.sqrt 2)

def fShiftLongRate (p : ChartParameters) (q v : FShiftJet) : ℝ :=
  let w := fShiftQuadRates p q v
  p.b*v.z-p.a*((w.2.1+w.2.2.1)/Real.sqrt 2)

def fShiftArcPos (p : ChartParameters) (q : FShiftJet) : ℝ :=
  Real.sinh p.η*q.t+Real.cosh p.η*fShiftLongZero p q

def fShiftTimeRate (p : ChartParameters) (q v : FShiftJet) : ℝ :=
  Real.cosh p.η*v.t+Real.sinh p.η*fShiftLongRate p q v

def fShiftArcRate (p : ChartParameters) (q v : FShiftJet) : ℝ :=
  Real.sinh p.η*v.t+Real.cosh p.η*fShiftLongRate p q v

def fShiftLabRate (p : ChartParameters) (q v : FShiftJet) : Laboratory :=
  let w := fShiftQuadRates p q v
  let ell := fShiftArcPos p q
  let dl := fShiftArcRate p q v
  ![fShiftTimeRate p q v,-Real.sin ell*dl,Real.cos ell*dl,
    w.1*Real.cos q.y-B p.S0 p.d q.x*(Real.sin q.y*v.y),
    w.1*Real.sin q.y+B p.S0 p.d q.x*(Real.cos q.y*v.y)]

theorem literal_f_shift_lab_rate_actual
    (p : ChartParameters) (q v : FShiftJet) (R : ℝ) (hd : p.d≠0) (hR : 0<R)
    (hq : q.x∈Ioo (-R) R) (hB : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2)
    (hF : ∀ i, AnalyticAt ℝ (fun r => movingLaboratory p r i) (literalFShiftPoint p q)) :
    (targetVelocity (movingLaboratory p) (movingU p) (movingInv p)
      (literalFShiftPoint p v) (literalFShiftPoint p q)).1=fShiftLabRate p q v := by
  let q₀ := literalFShiftPoint p q
  let v₀ := literalFShiftPoint p v
  let L := straight q₀ v₀
  let A := fShiftLine q v
  let w := fShiftQuadRates p q v
  have hL : L 0=q₀ := by simp [L,straight]
  have hr := physical_f_shift_quad_first_rates p q v R hd hR hq hB
  have hR0 : HasDerivAt (fun s => (fShiftQuadCoordinates p (fShiftLine q v s)).1) w.1 0 := by
    simpa using hr.hasFDerivAt.fst.hasDerivAt
  have hF0 : HasDerivAt (fun s => (fShiftQuadCoordinates p (fShiftLine q v s)).2.1) w.2.1 0 := by
    simpa using hr.hasFDerivAt.snd.fst.hasDerivAt
  have hZ0 : HasDerivAt (fun s => (fShiftQuadCoordinates p (fShiftLine q v s)).2.2.1) w.2.2.1 0 := by
    simpa using hr.hasFDerivAt.snd.snd.fst.hasDerivAt
  have hY := quiet_native_affine_rate q.y v.y
  have hL0 : HasDerivAt (fun s => fShiftLongZero p (A s)) (fShiftLongRate p q v) 0 := by
    exact ((quiet_native_affine_rate q.z v.z).const_mul p.b).fun_sub
      (((hF0.fun_add hZ0).div_const (Real.sqrt 2)).const_mul p.a)
  let t' (s : ℝ) := (A s).t
  have ht : HasDerivAt t' v.t 0 := quiet_native_affine_rate q.t v.t
  have hT : HasDerivAt (fun s => Real.cosh p.η*t' s+Real.sinh p.η*fShiftLongZero p (A s))
      (fShiftTimeRate p q v) 0 :=
    (ht.const_mul (Real.cosh p.η)).fun_add (hL0.const_mul (Real.sinh p.η))
  have hArc : HasDerivAt (fun s => fShiftArcPos p (A s)) (fShiftArcRate p q v) 0 :=
    (ht.const_mul (Real.sinh p.η)).fun_add (hL0.const_mul (Real.cosh p.η))
  have hCos := hArc.cos
  have hSin := hArc.sin.const_add 2
  have hX := hR0.fun_mul hY.cos
  have hY' := hR0.fun_mul hY.sin
  have h0 : A 0=q := by cases q; simp [A,fShiftLine]
  funext i
  have hD := (hF i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv q₀ v₀) hL.symm
  have he : (fun s => movingLaboratory p (L s) i)=fun s =>
      literalFShiftLab p (A s).t (A s).x (A s).z (A s).y (A s).h i := by
    funext s
    change movingLaboratory p (straight (literalFShiftPoint p q) (literalFShiftPoint p v) s) i=_
    rw [←literal_f_shift_line_is_affine]
    exact congrFun (exact_literal_f_shift p (A s).t (A s).x (A s).z (A s).y (A s).h).1 i
  change HasDerivAt (fun s => movingLaboratory p (L s) i)
    (fderiv ℝ (fun r => movingLaboratory p r i) q₀ v₀) 0 at hD
  rw [he] at hD
  change fderiv ℝ (fun r => movingLaboratory p r i) q₀ v₀=fShiftLabRate p q v i
  fin_cases i
  · exact hD.unique hT
  · simpa [fShiftLabRate,h0] using hD.unique hCos
  · simpa [fShiftLabRate,h0] using hD.unique hSin
  · simpa [fShiftLabRate,h0,fShiftQuadCoordinates,fShiftQuadRates,w,fShiftLine,sub_eq_add_neg,neg_mul] using hD.unique hX
  · simpa [fShiftLabRate,h0,fShiftQuadCoordinates,fShiftQuadRates,w,fShiftLine] using hD.unique hY'

theorem literal_f_shift_lab_quadratic (p : ChartParameters) (q v : FShiftJet) :
    laboratoryPair (fShiftLabRate p q v) (fShiftLabRate p q v)=
      -(fShiftTimeRate p q v)^2+(fShiftArcRate p q v)^2+(fShiftQuadRates p q v).1^2+
      (B p.S0 p.d q.x*v.y)^2 := by
  let T := fShiftTimeRate p q v
  let a := -Real.sin (fShiftArcPos p q)*fShiftArcRate p q v
  let b := Real.cos (fShiftArcPos p q)*fShiftArcRate p q v
  let x := (fShiftQuadRates p q v).1*Real.cos q.y-B p.S0 p.d q.x*(Real.sin q.y*v.y)
  let y := (fShiftQuadRates p q v).1*Real.sin q.y+B p.S0 p.d q.x*(Real.cos q.y*v.y)
  change -(T*T)+a*a+b*b+x*x+y*y=_
  dsimp only [T,a,b,x,y]
  have hA := Real.sin_sq_add_cos_sq (fShiftArcPos p q)
  have hY := Real.sin_sq_add_cos_sq q.y
  linear_combination (fShiftArcRate p q v)^2*hA+
    ((fShiftQuadRates p q v).1^2+(B p.S0 p.d q.x*v.y)^2)*hY

#print axioms literal_f_shift_lab_rate_actual
#print axioms literal_f_shift_lab_quadratic
end
end SAQG.Sections.Gravity.MaterialGramConnection

