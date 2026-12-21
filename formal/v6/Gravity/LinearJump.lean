import Gravity.FlatAlgebra
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! §8.5.1 first Lorentzian sign, in affine rest coordinates.
After metric interpolation the plus and minus trace covariants share their
spatial block. This module derives the vanishing normal term, the jump factor
2 and sign, and gives the linear weak hinge identity *from explicit oriented
facet Stokes data*. It does not prove global Minkowski face gluing or the
Stokes/geodesic estimates for the actual mesh. -/
namespace SAQG.Sections.Gravity
open SAQG.Gravity
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
open Lean.Grind

section RealBoost
/-- Coordinates are (n,m); null axes (1,±1) give the two measured inner
products. Near the future unit normal at 0 the arguments are positive; the
derivative formula is independent of the variation of its time component. -/
theorem rapidity_differential (T X : ℝ → ℝ) (T' X' : ℝ)
    (atT : T 0=1) (atX : X 0=0)
    (ht : HasDerivAt T T' 0) (hx : HasDerivAt X X' 0) :
    HasDerivAt (fun s => (1/2 : ℝ) * Real.log ((T s+X s)/(T s-X s))) X' 0 := by
  have hd : T 0-X 0≠0 := by simp [atT,atX]
  have h := (ht.add hx).div (ht.sub hx) hd
  have hl := h.log (by simp [atT,atX])
  convert hl.const_mul (1/2:ℝ) using 1
  simp [atT,atX]
  ring
end RealBoost

section Jump
variable {K : Type} [Lean.Grind.CommRing K]

/-- In signature (-,+,+,+) the contraction p⁰⁰−η⁰⁰ tr_eta p is just the
spatial trace. Therefore tangential matching kills the hypersurface normal
component. The tangential jump p⁰ⁱ uses the *negative* raised time component. -/
def traceEta (j00 j11 j22 j33 : K) := -j00+j11+j22+j33
theorem linear_scalar_normal (j00 j11 j22 j33 : K)
    (h11 : j11=0) (h22 : j22=0) (h33 : j33=0) :
    j00+traceEta j00 j11 j22 j33=0 := by
  unfold traceEta; grind

inductive Side where
  | right | left

/-- Positive circuit crosses from future to past on right and past to future
on left. The corresponding conormal points toward the hinge. -/
def outwardReading (side : Side) (jump : K) : K :=
  match side with | .right => -jump | .left => jump

/-- Symmetric tetrad map raises one time index and carries a factor 1/2;
crossing in the reverse direction reverses the future-minus-past jump. -/
def activeMismatch (half : K) (side : Side) (jump : K) : K :=
  match side with | .right => -half*(-jump) | .left => -half*jump

/-- Defect is the negative active coordinate-frame transport in the oriented
branch. This fixes the sign in the hinge term rather than assuming it. -/
theorem crossing_sign (half : K) (h2 : 2*half=1) (side : Side) (jump : K) :
    2*(-activeMismatch half side jump)=outwardReading side jump := by
  cases side <;> dsimp [activeMismatch,outwardReading] <;> grind

/-- Distributional curvature with derivatives transferred to a fixed test:
ordered face measures on triangle facets, and actual integrated facet Stokes
terms. A dual line is contracted on each incidence. -/
structure WeakLinearData (T H : Type) where
  facets : List T
  hinges : List H
  side : T → H → Side
  jump : T → H → K
  measuredAreaTest : H → K
  facetAction : T → K
  stokes : ∀ t, facetAction t=tot hinges
    (fun h => outwardReading (side t h) (jump t h)*measuredAreaTest h)

def defectVariation {T H : Type} (D : WeakLinearData (K:=K) T H) (half : K) (h : H) :=
  tot D.facets (fun t => -activeMismatch half (D.side t h) (D.jump t h))

/-- Eq. normal:jump in a flat, Stokes-valid chart with signed developed stars.
Facet Stokes is input as an ordinary scalar distribution pairing, not in
terms of the unknown hinge rapidity. Coupling appears nowhere in this identity. -/
theorem flat_linear_identity {T H : Type} (D : WeakLinearData (K:=K) T H)
    (half : K) (h2 : 2*half=1) :
    tot D.facets D.facetAction =
      2*tot D.hinges (fun h => defectVariation D half h*D.measuredAreaTest h) := by
  rw [tot_ext _ _ _ D.stokes,tot_swap,←tot_smul]
  apply tot_ext; intro h
  unfold defectVariation
  rw [←tot_muls,←tot_smul]
  apply tot_ext; intro t
  have s:=crossing_sign half h2 (D.side t h) (D.jump t h)
  grind
end Jump
end SAQG.Sections.Gravity

namespace SAQG.Sections.Gravity
open SAQG.Gravity
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
open Lean.Grind

section Gluing
variable {K : Type} [Lean.Grind.CommRing K]

/-- A normal-plane tangent and its first-order correction. Quadratic products
of infinitesimals are discarded by construction, and the frame zeroth-order
part is held fixed (a developed affine star). -/
structure NVec (K : Type) where
  time : K
  axis : K

structure NJet (K : Type) where
  v : NVec K
  dv : NVec K

structure MetricJet (K : Type) where
  p00 : K
  p01 : K
  p11 : K

def eta (u v : NVec K) : K := -u.time*v.time+u.axis*v.axis
def perturb (p : MetricJet K) (u v : NVec K) : K :=
  p.p00*u.time*v.time+p.p01*(u.time*v.axis+u.axis*v.time)+p.p11*u.axis*v.axis

def flatJetPair (u v : NJet K) : K×K :=
  (eta u.v v.v,eta u.dv v.v+eta u.v v.dv)

def raiseMetric (p : MetricJet K) (v : NVec K) : NVec K :=
  ⟨-(p.p00*v.time+p.p01*v.axis),p.p01*v.time+p.p11*v.axis⟩

def addNV (u v : NVec K) : NVec K := ⟨u.time+v.time,u.axis+v.axis⟩
def mulNV (a : K) (v : NVec K) : NVec K := ⟨a*v.time,a*v.axis⟩

/-- Symmetric tetrad, derived using raising with signature (-,+). -/
def metricFrame (half : K) (p : MetricJet K) (v : NVec K) : NJet K :=
  ⟨v,mulNV half (raiseMetric p v)⟩

theorem frame_realizes_metric (half : K) (h2 : 2*half=1) (p : MetricJet K) (u v : NVec K) :
    flatJetPair (metricFrame half p u) (metricFrame half p v) = (eta u v,perturb p u v) := by
  apply Prod.ext
  · rfl
  · simp [flatJetPair,metricFrame,eta,perturb,mulNV,raiseMetric]
    grind

/-- Infinitesimal Lorentz stabilizer on the normal plane. Distinct from a
finite exact boost outside this first-order algebra. -/
def boostJet (b : K) (v : NJet K) : NJet K :=
  ⟨v.v,addNV v.dv ⟨b*v.v.axis,b*v.v.time⟩⟩

theorem boost_jet_isometry (b : K) (u v : NJet K) :
    flatJetPair (boostJet b u) (boostJet b v)=flatJetPair u v := by
  apply Prod.ext
  · rfl
  · simp [flatJetPair,boostJet,eta,addNV]; grind

theorem boost_jet_composes (b c : K) (v : NJet K) :
    boostJet c (boostJet b v)=boostJet (c+b) v := by
  cases v with | mk v dv =>
    rcases v with ⟨v0,v1⟩; rcases dv with ⟨dv0,dv1⟩
    simp [boostJet,addNV]
    constructor <;> grind

/-- Matching the same tangent in two adjacent frame jets imposes a genuine
equation. For a spacelike shared facet the ray is (0,1), and equality of the
spatial metric on that facet is sufficient for *existence* of a boost taking
the represented ray to itself across the interface. A mixed jump fixes it
uniquely (even without postulating the connection sign). -/
theorem gluing_parameter (half : K) (after before : MetricJet K) (b : K) :
    boostJet b (metricFrame half before ⟨0,1⟩)
      = metricFrame half after ⟨0,1⟩ ↔
        (half*before.p11=half*after.p11 ∧ b= -half*(after.p01-before.p01)) := by
  simp [boostJet,metricFrame,addNV,mulNV,raiseMetric]
  constructor
  · intro h
    exact ⟨by grind,by grind⟩
  · intro h
    exact ⟨by grind,by grind⟩

/-- In the nondegenerate chart half is 1/2, so variation of the shared first
fundamental form cannot be repaired by a normal boost. This is the
model-level obstruction behind the tangential continuity condition for
normal:jump. -/
theorem mismatch_no_gluing (half : K) (h2 : 2*half=1) (after before : MetricJet K)
    (bad : before.p11≠after.p11) :
    ¬ ∃ b, boostJet b (metricFrame half before ⟨0,1⟩)
        = metricFrame half after ⟨0,1⟩ := by
  rintro ⟨b,h⟩
  have a := (gluing_parameter half after before b).mp h
  have k := congrArg (fun x : K => 2*x) a.1
  exact bad (by grind)

def gluingRapidity (half : K) (after before : MetricJet K) : K :=
  -half*(after.p01-before.p01)

theorem gluing_works (half : K) (after before : MetricJet K)
    (same : before.p11=after.p11) :
    boostJet (gluingRapidity half after before) (metricFrame half before ⟨0,1⟩)
      = metricFrame half after ⟨0,1⟩ := by
  apply (gluing_parameter _ _ _ _).mpr
  simp [same,gluingRapidity]

/-- The two actual positive-winding crossing directions in the developed
Minkowski plane. This builds the sign from the shared-frame gluing solution,
not from a definition of the curvature pairing as minus twice the holonomy. -/
def crossingGluing (half : K) (side : Side) (future past : MetricJet K) : K :=
  match side with
  | .right => gluingRapidity half past future
  | .left => gluingRapidity half future past

theorem crossing_is_derived (half : K) (side : Side) (future past : MetricJet K) :
    crossingGluing half side future past = activeMismatch half side (future.p01-past.p01) := by
  cases side <;> simp [crossingGluing,gluingRapidity,activeMismatch] <;> grind

def runBoosts (bs : List K) (v : NJet K) : NJet K :=
  match bs with
  | [] => v
  | b::rest => boostJet b (runBoosts rest v)

theorem first_order_holonomy (bs : List K) (v : NJet K) :
    runBoosts bs v=boostJet (tot bs id) v := by
  induction bs with
  | nil => cases v with | mk v dv =>
    rcases v with ⟨v0,v1⟩; rcases dv with ⟨dv0,dv1⟩
    simp [runBoosts,boostJet,tot,addNV]; constructor <;> grind
  | cons b rest ih => rw [runBoosts,ih,boost_jet_composes]; rfl

/-- In common developed coordinates a full hinge loop is tested on its
future unit normal. The measured axial first derivative equals its boost
parameter; the signed defect is its negative. -/
theorem holonomy_measure (bs : List K) :
    (runBoosts bs ⟨⟨1,0⟩,⟨0,0⟩⟩).dv.axis=tot bs id := by
  rw [first_order_holonomy]
  simp [boostJet,addNV]; grind

/-- This useful sanity check avoids mistaking covariant jump signs for a real
boost when all rest axes are fixed and a list simply revisits the same
sequence of frame coordinates. Such jumps telescope exactly. -/
theorem fixed_axes_telescopes (half : K) (p q r : MetricJet K) :
    gluingRapidity half r q+gluingRapidity half q p=gluingRapidity half r p := by
  dsimp [gluingRapidity]; grind
end Gluing
end SAQG.Sections.Gravity

namespace SAQG.Sections.Gravity
open SAQG.Gravity
open Lean.Grind

section RealizedWeak
variable {K : Type} [Lean.Grind.CommRing K]

/-- Metrics indexed by the two oriented sides. All packet components use the
same developed time/spatial basis per crossing; their signed tangent (0,1)
is the common tangent of those sides. Hinge-independent representation of a
full face frame is a geometric realization to establish for the input data. -/
structure DevelopedLinearStar (T H : Type) where
  facets : List T
  hinges : List H
  side : T → H → Side
  future : T → H → MetricJet K
  past : T → H → MetricJet K
  tangential : ∀ t h, (future t h).p11=(past t h).p11
  measureTest : H → K
  facetDistribution : T → K
  orientedStokes : ∀ t, facetDistribution t=tot hinges
    (fun h => outwardReading (side t h) ((future t h).p01-(past t h).p01)*measureTest h)

def DevelopedLinearStar.actualHolonomy {T H : Type} (D : DevelopedLinearStar (K:=K) T H)
    (half : K) (h : H) : NJet K :=
    runBoosts (D.facets.map fun t => crossingGluing half (D.side t h) (D.future t h) (D.past t h))
      ⟨⟨1,0⟩,⟨0,0⟩⟩

def DevelopedLinearStar.weakData {T H : Type} (D : DevelopedLinearStar (K:=K) T H) :
    WeakLinearData (K:=K) T H :=
    ⟨D.facets,D.hinges,D.side,fun t h => (D.future t h).p01-(D.past t h).p01,
      D.measureTest,D.facetDistribution,D.orientedStokes⟩

theorem actual_local_gluings {T H : Type} (D : DevelopedLinearStar (K:=K) T H)
    (half : K) (t : T) (h : H) :
    match D.side t h with
    | .right => boostJet (crossingGluing half .right (D.future t h) (D.past t h))
       (metricFrame half (D.future t h) ⟨0,1⟩) = metricFrame half (D.past t h) ⟨0,1⟩
    | .left => boostJet (crossingGluing half .left (D.future t h) (D.past t h))
       (metricFrame half (D.past t h) ⟨0,1⟩) = metricFrame half (D.future t h) ⟨0,1⟩ := by
  cases hS : D.side t h
  · exact gluing_works _ _ _ (D.tangential _ _)
  · exact gluing_works _ _ _ (D.tangential _ _).symm

private theorem tot_map_eq {T : Type} (xs : List T) (f : T → K) :
    tot (xs.map f) id = tot xs f := by
  induction xs with
  | nil => rfl
  | cons t xs ih => simp [tot,ih]

theorem actual_flat_linear_pairing {T H : Type} (D : DevelopedLinearStar (K:=K) T H)
    (half : K) (h2 : 2*half=1) :
    tot D.facets D.facetDistribution =
      2*tot D.hinges (fun h => -(D.actualHolonomy half h).dv.axis*D.measureTest h) := by
  have eq := flat_linear_identity D.weakData half h2
  dsimp only [DevelopedLinearStar.weakData] at eq
  rw [eq]
  congr 1
  apply tot_ext; intro h
  unfold DevelopedLinearStar.actualHolonomy defectVariation
  rw [holonomy_measure,tot_map_eq]
  have s := tot_ext D.facets
    (fun t => crossingGluing half (D.side t h) (D.future t h) (D.past t h))
    (fun t => activeMismatch half (D.side t h) ((D.future t h).p01-(D.past t h).p01))
    (fun t => crossing_is_derived _ _ _ _)
  have n := tot_smul D.facets (-1 : K)
    (fun t => activeMismatch half (D.side t h) ((D.future t h).p01-(D.past t h).p01))
  rw [s]
  have hh : tot D.facets (fun t => -activeMismatch half (D.side t h)
    ((D.future t h).p01-(D.past t h).p01)) = -(tot D.facets
    (fun t => activeMismatch half (D.side t h) ((D.future t h).p01-(D.past t h).p01))) := by
    have eq := tot_ext D.facets (fun t => -activeMismatch half (D.side t h) ((D.future t h).p01-(D.past t h).p01)) (fun t => (-1:K)*activeMismatch half (D.side t h)
      ((D.future t h).p01-(D.past t h).p01)) (by intro t; grind)
    rw [eq,n]; grind
  rw [hh]
end RealizedWeak

section FiniteFan
/-- Mixed component in a spacelike ray's *normalized* orthogonal rest frame.
Both the time and space axes have common squared norm 1-v² before
normalizing. Thus the mixed coefficient divides by 1-v², not sqrt(1-v²). -/
def rayStrain (v : ℚ) (p : MetricJet ℚ) : ℚ :=
  perturb p ⟨1,v⟩ ⟨v,1⟩ / (1-v^2)
def rayTangential (v : ℚ) (p : MetricJet ℚ) : ℚ := perturb p ⟨v,1⟩ ⟨v,1⟩
def zeroMetric : MetricJet ℚ := ⟨0,0,0⟩
def wedgeMetric : MetricJet ℚ := ⟨4,0,-1⟩

/-- Two right rays with slopes +1/2 and -1/2 bound one perturbed wedge;
two left rays with slopes ±1/3 separate unperturbed wedges. All are spacelike.
The wedge perturbation matches the actual tangential metric on both its
bounding rays. A common rest basis would incorrectly cancel the jumps. -/
theorem nonflat_fan_witness :
    (∀ v ∈ ([1/2,-1/2,1/3,-1/3] : List ℚ), 0<eta ⟨v,1⟩ ⟨v,1⟩) ∧
    rayTangential (1/2) zeroMetric=rayTangential (1/2) wedgeMetric ∧
    rayTangential (-1/2) zeroMetric=rayTangential (-1/2) wedgeMetric ∧
    -((1/2 : ℚ)*(rayStrain (1/2) wedgeMetric-rayStrain (1/2) zeroMetric)) -
     (1/2 : ℚ)*(rayStrain (-1/2) zeroMetric-rayStrain (-1/2) wedgeMetric) = -2 := by
  constructor
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with h|h|h|h <;> subst v <;> norm_num [eta]
  · norm_num [rayTangential,rayStrain,perturb,zeroMetric,wedgeMetric]
end FiniteFan
end SAQG.Sections.Gravity
