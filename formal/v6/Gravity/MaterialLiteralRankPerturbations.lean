import Gravity.MaterialLiteralTangentRows

/-! Exact physical f-shift and latitude perturbations inside the original
thirteen-offset field, so the remaining columns can be differentiated
without using unrelated surrogate paths. -/
open Matrix
open scoped Matrix
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 950000

def literalFShiftOffsets (p : ChartParameters) (h : ℝ) : FieldOffsets :=
  ![-p.a*(h/Real.sqrt 2)*Real.sinh p.η,-p.a*(h/Real.sqrt 2)*Real.cosh p.η,
    0,0,0,0,0,0,0,-h/Real.sqrt 2,p.b*(h/Real.sqrt 2)/p.a,0,0]

def literalFShiftLab (p : ChartParameters) (t x z y h : ℝ) : Laboratory :=
  let L := p.b*z-p.a*((f p.S0 p.d x+h+Z p.S0 p.d x)/Real.sqrt 2)
  let T := Real.cosh p.η*t+Real.sinh p.η*L
  let ell := Real.sinh p.η*t+Real.cosh p.η*L
  ![T,Real.cos ell,2+Real.sin ell,B p.S0 p.d x*Real.cos y,B p.S0 p.d x*Real.sin y]

def literalFShiftCompact (p : ChartParameters) (x z y h : ℝ) : M3 :=
  referenceCompact p.κ p.k y
    ((Z p.S0 p.d x-(f p.S0 p.d x+h))/Real.sqrt 2)
    (z+p.b*((f p.S0 p.d x+h+Z p.S0 p.d x)/Real.sqrt 2)/p.a) p.θ 0

theorem exact_literal_f_shift (p : ChartParameters) (t x z y h : ℝ) :
    movingLaboratory p ((t,x,z,y),literalFShiftOffsets p h)=literalFShiftLab p t x z y h ∧
    movingU p ((t,x,z,y),literalFShiftOffsets p h)=literalFShiftCompact p x z y h := by
  let g : MovingInput := ((t,x,z,y),literalFShiftOffsets p h)
  let L := p.b*z-p.a*((f p.S0 p.d x+h+Z p.S0 p.d x)/Real.sqrt 2)
  have hT : tSource p g+g.2 0=Real.cosh p.η*t+Real.sinh p.η*L := by
    simp [g,tSource,ct,cx,cz,literalFShiftOffsets,L]
    ring
  have hA : arcSource p g+g.2 1=Real.sinh p.η*t+Real.cosh p.η*L := by
    simp [g,arcSource,ct,cx,cz,literalFShiftOffsets,L]
    ring
  have hZ : centralSource p g+g.2 9=(Z p.S0 p.d x-(f p.S0 p.d x+h))/Real.sqrt 2 := by
    simp [g,centralSource,cx,literalFShiftOffsets]
    ring
  have hB : axialSource p g+g.2 10=z+p.b*((f p.S0 p.d x+h+Z p.S0 p.d x)/Real.sqrt 2)/p.a := by
    simp [g,axialSource,cz,cx,literalFShiftOffsets]
    ring
  have hO : offOffset g=0 := by simp [g,offOffset,literalFShiftOffsets]
  constructor
  · change movingLaboratory p g=_
    unfold movingLaboratory movingActualField
    dsimp only
    rw [hT,hA]
    simp [literalFShiftLab,L,g,literalFShiftOffsets,cy,cx]
  · change movingU p g=_
    unfold movingU movingActualField
    dsimp only
    rw [hO,hZ,hB]
    simp [literalFShiftCompact,g,literalFShiftOffsets,cy,movingRegisteredCompact,referenceCompact]

def literalLatitudeOffsets (h : ℝ) : FieldOffsets := ![0,0,0,0,0,0,0,0,0,0,0,h,0]

theorem exact_literal_latitude_shift (p : ChartParameters) (q : Spacetime) (h : ℝ) :
    movingLaboratory p (q,literalLatitudeOffsets h)=movingLaboratory p (q,0) ∧
    movingU p (q,literalLatitudeOffsets h)=movingU {p with θ := p.θ+h} (q,0) := by
  constructor
  · simp [movingLaboratory,movingActualField,literalLatitudeOffsets,ct,cx,cy,cz,arcSource,tSource]
  · simp [movingU,movingActualField,literalLatitudeOffsets,offOffset,ct,cx,cy,cz,
      centralSource,axialSource,movingRegisteredCompact]

#print axioms exact_literal_f_shift
#print axioms exact_literal_latitude_shift
end
end SAQG.Sections.Gravity.MaterialGramConnection

