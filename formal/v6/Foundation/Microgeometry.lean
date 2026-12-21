import Std

/-!
# SAQG common preparation, regular ribbon, and registered contacts

Source of record: *The dynamics of shared area*, sixth edition, 124 pp.,
revision 45f0de419440aa86d08b2ddceabcf7a812ec4e9f, papers/theory/main.tex.
Here `Registered` concerns the operands of an actual finite-width meeting,
not a projection between spatially separated places. Vector/gauge/gluing
dynamics and the physical construction of smooth cut data are separate.
-/

set_option autoImplicit false
namespace SAQG.Foundation

open Lean.Grind
universe u v w z

inductive EndSide where
  | start
  | finish
  deriving BEq, DecidableEq, Repr

def EndSide.reverse : EndSide → EndSide
  | .start => .finish
  | .finish => .start

theorem EndSide.reverse_involutive (s : EndSide) : s.reverse.reverse = s := by cases s <;> rfl

def EndSide.sign {K : Type u} [CommRing K] : EndSide → K
  | .start => -1
  | .finish => 1

theorem EndSide.sign_reverse {K : Type u} [CommRing K] (s : EndSide) :
    s.reverse.sign = -(s.sign : K) := by cases s <;> simp [reverse, sign] <;> grind

/-- Ribbon ends are not extra physical guides. Each is a chosen side of a
single guide. A finite occupied comparison selects ends, not just locations. -/
abbrev EndId (ribbons : Nat) := Fin ribbons × EndSide

/-- Frame data of a material chart and the ribbon's relative current
carry distinct types, even where located at the same point. -/
structure ChartPoint (Point : Type u) (Frame : Type v) (Width : Type w) where
  center : Point
  halfWidth : Width
  compactFrame : Frame

/-- Lean encoding of the finite incidence and measured (not summed-for-free)
registration of the preparation. The width is per guide; a more resolved
profile is represented by choosing `Width` to be a type of profiles. -/
structure RibbonNetwork (Point : Type u) (Frame : Type v) (Width : Type w) (Area : Type z)
    (ribbons contacts : Nat) where
  endPoint : Fin ribbons → EndSide → Point
  endFrame : Fin ribbons → EndSide → Frame
  endArea : Fin ribbons → EndSide → Area
  width : Fin ribbons → Width
  atMeeting : Fin ribbons → EndSide → Option (Fin contacts)
  meetingPoint : Fin contacts → Point
  meetingFrame : Fin contacts → Frame

/-- The relevant physical center and frame must agree after transport. -/
def RibbonNetwork.Registered {Point : Type u} {Frame : Type v} {Width : Type w} {Area : Type z}
    {ribbons contacts : Nat} (n : RibbonNetwork Point Frame Width Area ribbons contacts) : Prop :=
  ∀ (e : Fin ribbons) (s : EndSide) (j : Fin contacts),
    n.atMeeting e s = some j →
      n.endPoint e s = n.meetingPoint j ∧ n.endFrame e s = n.meetingFrame j

/-- Comparison of a matched pair is stricter than membership in a meeting.
In particular the two ends must be different and have opposite orientations. -/
structure RibbonNetwork.MatchedPair {Point : Type u} {Frame : Type v}
    {Width : Type w} {Area : Type z} {ribbons contacts : Nat}
    (n : RibbonNetwork Point Frame Width Area ribbons contacts) where
  junction : Fin contacts
  plusEnd : EndId ribbons
  minusEnd : EndId ribbons
  plusAt : n.atMeeting plusEnd.1 plusEnd.2 = some junction
  minusAt : n.atMeeting minusEnd.1 minusEnd.2 = some junction
  distinctEnds : plusEnd ≠ minusEnd
  opposite : plusEnd.2.reverse = minusEnd.2
  areaMatches : n.endArea plusEnd.1 plusEnd.2 = n.endArea minusEnd.1 minusEnd.2

/-- A physically local comparison cannot silently compare remote frame marks. -/
theorem RibbonNetwork.MatchedPair.colocated {Point : Type u} {Frame : Type v}
    {Width : Type w} {Area : Type z} {ribbons contacts : Nat}
    {n : RibbonNetwork Point Frame Width Area ribbons contacts}
    (p : n.MatchedPair) (h : n.Registered) :
    n.endPoint p.plusEnd.1 p.plusEnd.2 = n.endPoint p.minusEnd.1 p.minusEnd.2 ∧
    n.endFrame p.plusEnd.1 p.plusEnd.2 = n.endFrame p.minusEnd.1 p.minusEnd.2 := by
  have hp := h _ _ _ p.plusAt
  have hm := h _ _ _ p.minusAt
  exact ⟨hp.1.trans hm.1.symm, hp.2.trans hm.2.symm⟩

/-- Each occupied cap has recorded shape and color acceptances; assignment
does not itself assert matched phase coherence or a spectral gap. -/
structure ContactBinding (ProperTime Shape Color Carrier : Type u) where
  duration : ProperTime
  shapeAcceptance : Shape → Shape
  colorAcceptance : Color → Color
  reference : Carrier

def ContactBinding.IsProjective {ProperTime Shape Color Carrier : Type u}
    (c : ContactBinding ProperTime Shape Color Carrier) : Prop :=
  (∀ s, c.shapeAcceptance (c.shapeAcceptance s) = c.shapeAcceptance s) ∧
  (∀ s, c.colorAcceptance (c.colorAcceptance s) = c.colorAcceptance s)

structure SquaredLoads (K : Type u) where
  a : K
  b : K
  x : K

/-- Lines 190–212: proper long guide work J per physical copy; comparison
charge is 2F=MJ/(2π). State symbols do not generate an extra guide. -/
structure GuideCalibration (K : Type u) where
  workPerLength : K
  coupling : K
  pi : K
  copies : Nat

def natScalar {K : Type u} [CommRing K] : Nat → K
  | 0 => 0
  | n+1 => natScalar n + 1

def GuideCalibration.Normalized {K : Type u} [CommRing K] (c : GuideCalibration K) : Prop :=
  4*c.pi*c.coupling = natScalar c.copies * c.workPerLength

/-- Lines 136–185: each geometry, guide population, neutral record, and
support state records an independent part of the same preparation. -/
structure Preparation (K : Type u) (Geometry GuideState RecordState SupportState : Type v) where
  loads : SquaredLoads K
  guide : GuideCalibration K
  geometry : Geometry
  guides : GuideState
  neutralRecord : RecordState
  support : SupportState

/-- The input records every field on the common cut; no gauge constraint is
assumed just by packaging a state. `CutConstraints` below lists the predicates
that downstream theories still need to discharge. -/
structure CommonCut (Metric Pi Intersections Currents CurrentPi Carriers
    Junctions Occupations Shape Radiation External : Type u) where
  intrinsicMetric : Metric
  normalMomentum : Pi
  ribbonCurves : Intersections
  compactFields : Currents
  compactMomentum : CurrentPi
  carriers : Carriers
  junctions : Junctions
  occupations : Occupations
  shape : Shape
  radiation : Radiation
  external : External

structure CutConstraints (Cut : Type u) where
  tangent : Cut → Prop
  boundaryFlux : Cut → Prop
  gauss : Cut → Prop
  normalGravity : Cut → Prop
  spatialGravity : Cut → Prop

def CutConstraints.Satisfied {Cut : Type u} (s : CutConstraints Cut) (c : Cut) : Prop :=
  s.tangent c ∧ s.boundaryFlux c ∧ s.gauss c ∧ s.normalGravity c ∧ s.spatialGravity c

/-- Line 208: the held strain's pair response and inverse displacement
response are not identified. The local term is counted once. -/
def pairResidual {K : Type u} [CommRing K] (F z pair : K) : K := pair - F*z

theorem reconstruct_pair {K : Type u} [CommRing K] (F z pair : K) :
    F*z + pairResidual F z pair = pair := by unfold pairResidual; grind

structure PlaneVector (K : Type u) where
  u : K
  v : K
  deriving DecidableEq

structure Sym2 (K : Type u) where
  tt : K
  ts : K
  ss : K
  deriving DecidableEq

def Sym2.det {K : Type u} [CommRing K] (g : Sym2 K) : K := g.tt*g.ss - g.ts*g.ts

def Sym2.eval {K : Type u} [CommRing K] (g : Sym2 K) (r : PlaneVector K) : K :=
  g.tt*r.u*r.u + 2*g.ts*r.u*r.v + g.ss*r.v*r.v

/-- `compactGram` abbreviates exactly the entries ⟨j_a,j_b⟩ of the pullback,
not the compact frame of the laboratory. -/
structure SheetMetric (K : Type u) where
  q : Sym2 K
  compactGram : Sym2 K
  kappa : K

def SheetMetric.loaded {K : Type u} [CommRing K] (g : SheetMetric K) : Sym2 K :=
  ⟨g.q.tt+g.kappa*g.compactGram.tt, g.q.ts+g.kappa*g.compactGram.ts,
   g.q.ss+g.kappa*g.compactGram.ss⟩

theorem SheetMetric.load_eval {K : Type u} [CommRing K] (g : SheetMetric K) (r : PlaneVector K) :
    g.loaded.eval r = g.q.eval r + g.kappa*g.compactGram.eval r := by
  simp [loaded, Sym2.eval]; grind

/-- The equality in equation fifth:carrier:cone without requiring a
particular ordered-field implementation. Positivity of the Gram form
gives the stated sign on the regular branch. -/
theorem SheetMetric.projected_characteristic {K : Type u} [CommRing K]
    (g : SheetMetric K) (r : PlaneVector K) (h : g.loaded.eval r = 0) :
    g.q.eval r = -g.kappa*g.compactGram.eval r := by
  rw [load_eval] at h
  grind

/-- ADM cut Gram contractions. zz is |Z'|² in the positive metric,
vz is V·Z', vv is |V|². -/
structure ShellScalars (K : Type u) where
  lapse : K
  vv : K
  vz : K
  zz : K

def ShellScalars.metric {K : Type u} [CommRing K] (s : ShellScalars K) : Sym2 K :=
  ⟨s.vv - s.lapse*s.lapse, s.vz, s.zz⟩

def ShellScalars.transverseNormSq {K : Type u} [CommRing K] (s : ShellScalars K) (invZZ : K) : K :=
  s.vv - 2*(s.vz*invZZ)*s.vz + (s.vz*invZZ)*(s.vz*invZZ)*s.zz

theorem ShellScalars.transverse_eval {K : Type u} [CommRing K] (s : ShellScalars K)
    (invZZ : K) (h : s.zz*invZZ=1) :
    s.vz - (s.vz*invZZ)*s.zz = 0 := by grind

theorem ShellScalars.gram_split {K : Type u} [CommRing K] (s : ShellScalars K)
    (invZZ : K) (h : s.zz*invZZ=1) :
    -s.metric.det = s.zz*(s.lapse*s.lapse - s.transverseNormSq invZZ) := by
  have hnorm : s.transverseNormSq invZZ = s.vv - (s.vz*invZZ)*s.vz := by
    unfold transverseNormSq
    calc
      _ = s.vv - 2*(s.vz*invZZ)*s.vz + ((s.vz*invZZ)*s.vz)*(s.zz*invZZ) := by grind
      _ = _ := by rw [h]; grind
  rw [hnorm]
  simp [metric, Sym2.det]
  grind

section Witness
/-! Nonvacuity: two physical guides have a real shared contact at x=1,
but distinct exterior ends at x=0 and x=2, measured widths 2 and 3. -/

def twoGuides : RibbonNetwork Nat Bool Nat Nat 2 1 where
  endPoint e s := match e.val, s with
    | 0, .start => 0
    | 0, .finish => 1
    | _, .start => 1
    | _, .finish => 2
  endFrame _ _ := true
  endArea _ _ := 4
  width e := e.val + 2
  atMeeting e s := match e.val, s with
    | 0, .finish => some 0
    | 1, .start => some 0
    | _, _ => none
  meetingPoint _ := 1
  meetingFrame _ := true

theorem twoGuides_registered : twoGuides.Registered := by
  intro e s j h
  cases s <;> cases e with
  | mk n hn =>
      have hs : n = 0 ∨ n = 1 := by omega
      rcases hs with rfl | rfl <;> simp [twoGuides] at h ⊢

def twoGuidesPair : twoGuides.MatchedPair where
  junction := 0
  plusEnd := (0, .finish)
  minusEnd := (1, .start)
  plusAt := rfl
  minusAt := rfl
  distinctEnds := by decide
  opposite := rfl
  areaMatches := rfl

theorem twoGuides_nontrivial :
    twoGuides.endPoint 0 .start ≠ twoGuides.endPoint 1 .finish ∧
    twoGuides.width 0 ≠ twoGuides.width 1 ∧
    twoGuides.endArea 0 .finish > 0 ∧
    twoGuides.atMeeting 0 .start = none ∧
    twoGuides.endPoint twoGuidesPair.plusEnd.1 twoGuidesPair.plusEnd.2 =
      twoGuides.endPoint twoGuidesPair.minusEnd.1 twoGuidesPair.minusEnd.2 := by decide

end Witness
end SAQG.Foundation
