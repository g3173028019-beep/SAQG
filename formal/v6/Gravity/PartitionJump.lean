import Gravity.FacetIntegral
import Gravity.ContinuumReal

/-! A finite partition version of the linear jump argument. Same hinged
incidence set across charts; chart changes may add coboundary endpoint boosts
but no new physical angle. Explicit partition-of-unity and collar trace
relations separate this result from a general geodesic estimate. -/
namespace SAQG.Sections.Gravity
open SAQG.Gravity MeasureTheory Set Filter Topology
noncomputable section

/-- A change of adapted normal axes carries a potential on each intermediate
cut. The phase shift at every crossing is the difference of adjacent
potentials, with the outgoing state of each crossing used for the next.
A closed chain has identical first and final potentials. -/
inductive GaugePath {T : Type} (localized reference : T → ℝ) : List T → ℝ → ℝ → Prop where
  | nil (x : ℝ) : GaugePath localized reference [] x x
  | cons {x y z : ℝ} {t : T} {ts : List T} :
    localized t=reference t+y-x → GaugePath localized reference ts y z →
    GaugePath localized reference (t::ts) x z

theorem gauge_telescope {T : Type} {w ref : T → ℝ} {ts : List T} {x y : ℝ}
    (g : GaugePath w ref ts x y) : tot ts w=tot ts ref+y-x := by
  induction g with
  | nil => simp [tot]
  | cons he q ih => simp only [tot]; rw [he,ih]; ring

theorem closed_gauge {T : Type} {w ref : T → ℝ} {ts : List T} {x : ℝ}
    (g : GaugePath w ref ts x x) : tot ts w=tot ts ref := by
  have h := gauge_telescope g; linarith

private theorem integral_tot {U Y : Type} [MeasurableSpace Y] (μ : Measure Y)
    (xs : List U) (f : U → Y → ℝ) (hf : ∀ u ∈ xs, Integrable (f u) μ) :
    (∫ y, tot xs (fun u => f u y) ∂μ) = tot xs (fun u => ∫ y, f u y ∂μ) := by
  induction xs with
  | nil => simp [tot]
  | cons u xs ih =>
    have hfsub (u' : U) (m : u'∈xs) : Integrable (f u') μ := hf u' (by simp [m])
    have hint : Integrable (fun y => tot xs (fun u => f u y)) μ := by
      clear ih hf u
      induction xs with
      | nil => simp [tot]
      | cons w ys ih =>
        simp only [tot]
        apply Integrable.add
        · exact hfsub _ (by simp)
        · exact ih (by intro u hu; exact hfsub u (by simp [hu]))
    simp only [tot]
    rw [integral_add (hf u (by simp)) hint,ih hfsub]

structure PartitionedStar (U T H X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] where
  charts : List U
  chartsNoDup : charts.Nodup
  facets : List T
  hinges : List H
  hingesNoDup : hinges.Nodup
  patch : U → AnalyticLinearStar (T:=T) (H:=H) (X:=X)
  sameFacets : ∀ p, (patch p).facets=facets
  sameHinges : ∀ p, (patch p).hinges=hinges
  targetArea : H → Measure Y
  test : H → Y → ℝ
  χ : U → H → Y → ℝ
  unity : ∀ h, ∀ᵐ y ∂targetArea h, tot charts (fun p => χ p h y)=1
  testIntegrable : ∀ p h, Integrable (fun y => χ p h y * test h y) (targetArea h)
  patchTrace : ∀ p h, (patch p).hingeMeasure h=
    ∫ y, χ p h y * test h y ∂targetArea h
  referenceAngle : H → T → ℝ
  gauge : ∀ p h, ∃ start : ℝ, GaugePath
    (fun t => crossingGluing (1/2) ((patch p).side t h) ((patch p).future t h) ((patch p).past t h))
    (referenceAngle h) facets start start

def PartitionedStar.testedArea {U T H X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (A : PartitionedStar U T H X Y) (h : H) :=
  ∫ y, A.test h y ∂A.targetArea h

theorem area_partition {U T H X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (A : PartitionedStar U T H X Y) (h : H) :
    tot A.charts (fun p => (A.patch p).hingeMeasure h)=A.testedArea h := by
  rw [tot_ext A.charts _ _ (fun p => A.patchTrace p h)]
  rw [← integral_tot _ _ _ (fun p _ => A.testIntegrable p h)]
  unfold PartitionedStar.testedArea
  apply integral_congr_ae
  filter_upwards [A.unity h] with y hy
  rw [tot_muls,hy,one_mul]

/-- Fix a global flat deficit variation as the negative of physical frame
transport, independently of the measures and test functions. -/
def PartitionedStar.defectD {U T H X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (A : PartitionedStar U T H X Y) (h : H) := -tot A.facets (A.referenceAngle h)

theorem patch_transport {U T H X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (A : PartitionedStar U T H X Y) (p : U) (h : H) :
    -((A.patch p).asDeveloped.actualHolonomy (1/2) h).dv.axis=A.defectD h := by
  unfold DevelopedLinearStar.actualHolonomy PartitionedStar.defectD
  rw [holonomy_measure]
  congr 1
  simp only [AnalyticLinearStar.asDeveloped]
  rw [A.sameFacets]
  have mapped : tot (A.facets.map (fun t => crossingGluing (1/2) ((A.patch p).side t h)
      ((A.patch p).future t h) ((A.patch p).past t h))) id =
    tot A.facets (fun t => crossingGluing (1/2) ((A.patch p).side t h)
      ((A.patch p).future t h) ((A.patch p).past t h)) := by
    generalize A.facets = ts
    induction ts with
    | nil => rfl
    | cons t ts ih => simp only [List.map_cons,tot,id_eq,ih]
  rw [mapped]
  obtain ⟨s,g⟩ := A.gauge p h
  exact closed_gauge g

def PartitionedStar.flatTerm {U T H X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (A : PartitionedStar U T H X Y) (h : H) :=
    2 * A.defectD h * A.testedArea h

/-- This sum has exactly the registered hinge term shape used in
LocalChartEstimates. The left is assembled from actual collar integrations;
partition compatibility, not the desired weak limit, lets it be rearranged. -/
theorem partitioned_flat_identity {U T H X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (A : PartitionedStar U T H X Y) :
    tot A.charts (fun p => tot (A.patch p).facets (A.patch p).curvatureFacet) =
      tot A.hinges A.flatTerm := by
  have each (p : U) :
      tot (A.patch p).facets (A.patch p).curvatureFacet =
        tot A.hinges (fun h => 2*A.defectD h*(A.patch p).hingeMeasure h) := by
    rw [analytic_hinge_identity,A.sameHinges,←tot_smul]
    apply tot_ext; intro h
    rw [patch_transport A p h]; ring
  rw [tot_ext A.charts _ _ each,tot_swap]
  apply tot_ext; intro h
  rw [tot_smul,area_partition]
  rfl

/-- Supply a real bulk weak estimate for the sum of local observations. This
adapter forces its measure/test and incidence enumeration to be the exact
ones used by the linear hinge representation before generating flatWeak.
The estimate cannot be replaced by convergence of the unlinearized action. -/
theorem partitioned_flat_weak {U T H X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Nat → PartitionedStar U T H X Y) (target : ℝ)
    (bulkWeak : Tendsto (fun n => tot (A n).charts
       (fun p => tot ((A n).patch p).facets ((A n).patch p).curvatureFacet))
       atTop (𝓝 target)) :
    converges (fun n => tot (A n).hinges (A n).flatTerm) target := by
  apply (converges_tendsto _ _).mpr
  have h : (fun n => tot (A n).hinges (A n).flatTerm)=
    (fun n => tot (A n).charts (fun p => tot ((A n).patch p).facets ((A n).patch p).curvatureFacet)) :=
    funext (fun n => (partitioned_flat_identity (A n)).symm)
  rw [h]
  exact bulkWeak
end
end SAQG.Sections.Gravity

namespace SAQG.Sections.Gravity
open SAQG.Gravity MeasureTheory Set
noncomputable section
namespace PartitionWitness

/-- Use a one-point area sample to model an arbitrary constant-on-hinge
cross section. The parameter profile is genuinely integrated, not replaced
by asserted nonzero flux. The common test is split into two unequal weights. -/
def weight (p : Bool) : ℝ := if p then 3/4 else 1/4
def collar (p : Bool) : CollarTest Unit where
  width := 1
  positive_width := by norm_num
  measure := Measure.dirac ()
  φ := fun _ s => weight p*(1-s)
  dφ := fun _ _ => -(weight p)
  deriv := by
    intro _ x _
    convert (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).const_mul (weight p)) using 1 <;> simp
  integrable := by intro u; exact intervalIntegrable_const
  farZero := by intro u; simp

theorem collar_measure (p : Bool) : (collar p).hingeIntegral=weight p := by
  unfold CollarTest.hingeIntegral collar
  simp

def witnessSide (f : Bool) : Side := if f then .right else .left

def j (p f : Bool) : ℝ :=
  if p then if f then -2 else 2 else if f then -1 else 3

def patch (p : Bool) : AnalyticLinearStar (T:=Bool) (H:=Unit) (X:=Unit) where
  facets := [false,true]
  hinges := [()]
  side := fun f _ => witnessSide f
  future := fun f _ => ⟨0,j p f,0⟩
  past := fun _ _ => ⟨0,0,0⟩
  tangential := by intro f h; rfl
  collar := fun _ _ => collar p
  hingeMeasure := fun _ => weight p
  commonTrace := fun _ _ => collar_measure p
  incidence := fun _ _ => True
  zeroOutside := fun _ _ h => False.elim (h trivial)

def star : PartitionedStar Bool Bool Unit Unit Unit where
  charts := [false,true]
  chartsNoDup := by decide
  facets := [false,true]
  hinges := [()]
  hingesNoDup := by simp
  patch := patch
  sameFacets := fun _ => rfl
  sameHinges := fun _ => rfl
  targetArea := fun _ => Measure.dirac ()
  test := fun _ _ => 1
  χ := fun p _ _ => weight p
  unity := by intro h; filter_upwards [] with y; norm_num [tot,weight]
  testIntegrable := by intro p h; simp
  patchTrace := by intro p h; simp [patch]
  referenceAngle := fun _ _ => -1
  gauge := by
    intro p h
    refine ⟨0,?_⟩
    cases p
    · apply GaugePath.cons (y:= -(1/2:ℝ))
      · norm_num [patch,witnessSide,j,crossingGluing,gluingRapidity]
      · apply GaugePath.cons (y:=0)
        · norm_num [patch,witnessSide,j,crossingGluing,gluingRapidity]
        · exact GaugePath.nil 0
    · apply GaugePath.cons (y:=0)
      · norm_num [patch,witnessSide,j,crossingGluing,gluingRapidity]
      · apply GaugePath.cons (y:=0)
        · norm_num [patch,witnessSide,j,crossingGluing,gluingRapidity]
        · exact GaugePath.nil 0

/-- Actual phase transport is nonzero. One chart has different local crossing
angles from the reference chart but a closed endpoint gauge. Both integrated
collar contributions sum to the single weighted hinge term, namely 4. -/
theorem integrated_two_charts :
    tot star.charts (fun p => tot (star.patch p).facets (star.patch p).curvatureFacet)=4 := by
  rw [partitioned_flat_identity]
  norm_num [tot,PartitionedStar.flatTerm,PartitionedStar.defectD,PartitionedStar.testedArea,star]

end PartitionWitness
end
end SAQG.Sections.Gravity

namespace SAQG.Sections.Gravity
open SAQG.Gravity MeasureTheory Filter Topology
noncomputable section

/-- Adapter into the same registered mesh indices, for all smooth histories, all
charts at fixed positive radius, and every refinement. The real-topological
weak convergence supplied here is only of the linear bulk projections. -/
structure RegisteredPartition (U T X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    (P : SampledHistory (K:=ℝ)) where
  patch : (n : Nat) → ℝ → ℝ → PartitionedStar U T (P.H n) X Y
  sameHinges : ∀ n t r, (patch n t r).hinges=(P.mesh n t).hinges
  limit : ℝ → ℝ → ℝ
  chartRadius : ℝ
  bulkWeak : ∀ t r, 0<r → r≤chartRadius →
    Tendsto
      (fun n => tot (patch n t r).charts
        (fun p => tot ((patch n t r).patch p).facets ((patch n t r).patch p).curvatureFacet))
      atTop (𝓝 (limit t r))

def RegisteredPartition.linearizedTerm {U T X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : SampledHistory (K:=ℝ)} (Q : RegisteredPartition U T X Y P)
    (n : Nat) (t r : ℝ) (h : P.H n) : ℝ := (Q.patch n t r).flatTerm h

theorem RegisteredPartition.linearizedWeak {U T X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : SampledHistory (K:=ℝ)} (Q : RegisteredPartition U T X Y P) (t r : ℝ)
    (hr : 0<r) (hr' : r≤Q.chartRadius) :
    converges (fun n => tot (P.mesh n t).hinges (Q.linearizedTerm n t r)) (Q.limit t r) := by
  apply (converges_tendsto _ _).mpr
  have h : (fun n => tot (P.mesh n t).hinges (Q.linearizedTerm n t r)) =
    (fun n => tot (Q.patch n t r).charts
        (fun p => tot ((Q.patch n t r).patch p).facets
          ((Q.patch n t r).patch p).curvatureFacet)) := by
    funext n
    unfold RegisteredPartition.linearizedTerm
    rw [←Q.sameHinges n t r]
    exact (partitioned_flat_identity (Q.patch n t r)).symm
  rw [h]
  exact Q.bulkWeak t r hr hr'

/-- The constructive interface to the unchanged core. RemCount and the two
remainder statements are deliberately independent fields: neither is inferred
from finite patch data nor fixed to the desired convergence. -/
def RegisteredPartition.toLocalChartEstimates {U T X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : SampledHistory (K:=ℝ)} (Q : RegisteredPartition U T X Y P)
    (pos : 0<Q.chartRadius) (scale : Nat → ℝ)
    (Mc C : ℝ) (hMc : 0≤Mc) (hC : 0≤C) (target : ℝ → ℝ)
    (remCount : ∀ n t, tot (P.mesh n t).hinges (fun _ => (1:ℝ))*(scale n)^4≤Mc)
    (nonlinear : ∀ t r, 0<r → r≤Q.chartRadius → ∃ M : Nat, ∀ n, M≤n →
      ∀ h ∈ (P.mesh n t).hinges,
        close (C*((scale n)^4)*(r*r))
          (2*(P.test n t h*((P.mesh n t).registeredArea h*(P.wedges n t).defect h)))
          (Q.linearizedTerm n t r h))
    (continuum : ∀ t r, 0<r → r≤Q.chartRadius →
      close ((Mc*C)*(r*r)) (target t) (Q.limit t r)) :
    LocalChartEstimates P where
  radius := Q.chartRadius
  radiusPos := pos
  meshScale := scale
  countConst := Mc
  countNonneg := hMc
  errorConst := C
  errorNonneg := hC
  flatTerm := Q.linearizedTerm
  flatLimit := Q.limit
  smoothIntegral := target
  flatWeak := Q.linearizedWeak
  count := remCount
  nonlin := nonlinear
  continuumError := continuum
end
end SAQG.Sections.Gravity
