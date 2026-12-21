import Gravity.AffineStar

/-! A single explicit real-area, four-ray flat affine witness. The four 4-D
simplices and their geometric conormals come from AffineStar, while the signed
linearized gluing is the same mechanism as LinearJump. Tests are compact radial
profiles on an interior hinge collar. This covers one geometry, not arbitrarily
curved geodesic simplices. -/
namespace SAQG.Sections.Gravity.AffineStar
open SAQG.Gravity SAQG.Sections.Gravity MeasureTheory Set
noncomputable section

def rayCell (r : Bool×Bool) : Bool×Bool :=
  if r.1 then (r.2,false) else (false,r.2)
def rayNorm (r : Bool×Bool) : Coord := unitConormalRay (rayCell r) r.1
def covNormal (r : Bool×Bool) : Coord :=
  if r.1 then covector 3 (some 2) else covector 1 (some 0)

def derivedNormal (l : Coord) : Coord :=
  fun i => l i-(1001/85:ℝ)*(d4 l tilt)*tilt i

theorem raised_normal (l x : Coord) : lorentz (derivedNormal l) x=d4 l x := by
  unfold derivedNormal lorentz d4 tilt
  norm_num
  ring

def nfuture (r : Bool×Bool) : Coord :=
  let l := covNormal r
  fun i => -derivedNormal l i / Real.sqrt (-dualLorentz l)

theorem normal_norm (r : Bool×Bool) :
    lorentz (nfuture r) (nfuture r) = -1 := by
  let l := covNormal r
  have neg : dualLorentz l<0 := by
    cases r with | mk f s =>
      cases f
      · exact (reference_diagonal_facet 1 0 (by decide)).1
      · exact (reference_diagonal_facet 3 2 (by decide)).1
  have hs : 0 < Real.sqrt (-dualLorentz l) := Real.sqrt_pos.2 (neg_neg_iff_pos.mp (by linarith : -(-dualLorentz l)<0))
  have nh : lorentz (nfuture r) (nfuture r)=
      lorentz (derivedNormal l) (derivedNormal l)/(Real.sqrt (-dualLorentz l))^2 := by
    unfold nfuture lorentz d4
    dsimp [l]
    ring
  rw [nh, Real.sq_sqrt (by linarith),raised_normal]
  have h : d4 l (derivedNormal l)=dualLorentz l := by
    simp only [d4,derivedNormal,dualLorentz]
    ring
  rw [h]
  field_simp [neg.ne]

def pairQ1 (x : Coord) := (quotient x).1
def pairQ2 (x : Coord) := (quotient x).2

theorem ray_quotient (r : Bool×Bool) :
    quotient (normalRay (rayCell r) r.1) =
      if r.1 then (if r.2 then 1 else -1,0) else (0,if r.2 then 1 else -1) := by
  have hUq : quotient hU=(0,0) := by norm_num [quotient,hU]
  have hVq : quotient hV=(0,0) := by norm_num [quotient,hV]
  rcases r with ⟨f,s⟩
  cases f <;> cases s <;> norm_num [quotient,rayCell,normalRay,projectU,projectV,vertex,order,hU,hV]

/-- The perturbation is sym(dq1⊗dq2) in the southwest wedge, zero outside.
Its *actual* tangential restriction vanishes on both bounding rays (not an
assumption tacked onto the metric model). The continuation is constant in
the hinge variables. -/
def inWedge (x y : Coord) := pairQ1 x*pairQ2 y+pairQ2 x*pairQ1 y

theorem perturb_tangent_match (r : Bool×Bool) : inWedge (rayNorm r) (rayNorm r)=0 := by
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [inWedge,pairQ1,pairQ2,quotient,rayNorm,rayCell,unitConormalRay,
      normalRay,projectU,projectV,vertex,order,hU,hV]

def tailSign (r : Bool×Bool) : Side :=
  if r.1 then (if r.2 then .left else .right)
  else (if r.2 then .right else .left)

def mAxis (r : Bool×Bool) : Coord :=
  match tailSign r with | .right => rayNorm r | .left => fun i => -rayNorm r i

/-- Common future/past registration: exactly one wedge has the strain, so the
crossing on its two boundary rays has zero future perturbation and the same
nonzero past perturbation. Positive rays have no jump. -/
def localPast (r : Bool×Bool) : MetricJet ℝ :=
  if r.2 then ⟨0,0,0⟩ else
    ⟨inWedge (nfuture r) (nfuture r),
     inWedge (nfuture r) (mAxis r),
     inWedge (mAxis r) (mAxis r)⟩

theorem actual_two_sided_tangent (r : Bool×Bool) : (localPast r).p11=0 := by
  have h := perturb_tangent_match r
  unfold localPast
  split
  · rfl
  · cases hs : tailSign r
    · simpa [mAxis,hs] using h
    · have hs' : inWedge (fun i => -rayNorm r i) (fun i => -rayNorm r i)=
        inWedge (rayNorm r) (rayNorm r) := by
        unfold inWedge pairQ1 pairQ2 quotient; ring
      simpa [mAxis,hs,hs'] using h

abbrev AreaChart := ℝ×ℝ
def firstBox : Set ℝ := Icc (9/32) (5/16)
def areaBox : Set AreaChart := firstBox ×ˢ firstBox
def properArea : Measure AreaChart :=
  ENNReal.ofReal (Real.sqrt (991/2500)) • (volume.restrict areaBox)

def profile (xy : AreaChart) : ℝ :=
  (xy.1-9/32)^2 * (5/16-xy.1)^2 * (xy.2-9/32)^2 * (5/16-xy.2)^2

def actualWidth (r : Bool×Bool) : ℝ := rayLen (rayCell r) r.1/128

theorem actual_width_pos (r : Bool×Bool) : 0<actualWidth r := by
  obtain ⟨_,_,h⟩ := ray_is_orthogonal (rayCell r) r.1
  unfold actualWidth rayLen
  rw [h]
  cases r with | mk f s =>
    cases f <;> norm_num

/-- The explicit interval test uses proper length. The common physical radius
is |quotient|=1/128 on each axis; the shorter proper widths differ. -/
def realCollar (r : Bool×Bool) : CollarTest AreaChart where
  width := actualWidth r
  positive_width := actual_width_pos r
  measure := properArea
  φ := fun xy t => profile xy * (1-(t/actualWidth r)^2)^2
  dφ := fun xy t => profile xy * (2*(1-(t/actualWidth r)^2) *
    (-2*(t/actualWidth r)*(actualWidth r)⁻¹))
  deriv := by
    intro xy t ht
    have h := (((hasDerivAt_const t (1:ℝ)).sub
      (((hasDerivAt_id t).div_const (actualWidth r)).pow 2)).pow 2).const_mul (profile xy)
    convert h using 1
    · funext y; simp
    · simp
  integrable := by intro y; apply Continuous.intervalIntegrable; fun_prop
  farZero := by intro xy; rw [div_self (actual_width_pos r).ne']; ring

def realHinge : ℝ := ∫ xy, profile xy ∂properArea

theorem real_collar_trace (r : Bool×Bool) : (realCollar r).hingeIntegral=realHinge := by
  simp [CollarTest.hingeIntegral,realCollar,realHinge]

/-- Confirm the actual unit-conormal extrusion in every integration interval
lies in the previously verified affine mesh face; no global Stokes premise. -/
theorem realization_containment (r : Bool×Bool) (u v t : ℝ)
    (hu : u∈firstBox) (hv : v∈firstBox) (ht : 0≤t ∧ t≤actualWidth r) :
    let x : Coord := fun i => u*hU i+v*hV i+t*rayNorm r i
    (∀ j : Fin 5, 0≤bary (rayCell r) j x) ∧
      bary (rayCell r) (if r.1 then 3 else 1) x=0 := by
  let R := rayLen (rayCell r) r.1
  have hr : 0<R := by have h:=actual_width_pos r; unfold actualWidth at h; dsimp [R]; linarith
  have hs : 0≤t/R ∧ t/R≤1/128 := ⟨div_nonneg ht.1 hr.le,(div_le_iff₀ hr).mpr (by
    have h:=ht.2; unfold actualWidth at h; dsimp [R]; linarith)⟩
  have eq : (fun i => u*hU i+v*hV i+t*rayNorm r i) =
    orthogonalCollar (rayCell r) r.1 u v (t/R) := by
    funext i
    unfold orthogonalCollar rayNorm unitConormalRay
    dsimp [R]
    ring
  rw [eq]
  exact orthogonal_collar_in_mesh _ _ _ _ _ hu hv hs

def actualStar : AnalyticLinearStar (T:=Bool×Bool) (H:=Unit) (X:=AreaChart) where
  facets := [(true,false),(false,false),(true,true),(false,true)]
  hinges := [()]
  side := fun f _ => tailSign f
  future := fun _ _ => ⟨0,0,0⟩
  past := fun f _ => localPast f
  tangential := fun f _ => (actual_two_sided_tangent f).symm
  collar := fun f _ => realCollar f
  hingeMeasure := fun _ => realHinge
  commonTrace := fun f _ => real_collar_trace f
  incidence := fun _ _ => True
  zeroOutside := fun _ _ h => False.elim (h trivial)

/-- Verified normal-jump equality for this explicit four-simplex class and
a smooth-on-collar proper-area test profile. The global triangulation and
unrestricted arbitrary smooth tests are separate obligations. -/
theorem actual_star_jump :
    tot actualStar.facets actualStar.curvatureFacet =
       2*tot actualStar.hinges (fun h =>
         -(actualStar.asDeveloped.actualHolonomy (1/2) h).dv.axis*realHinge) := by
  exact analytic_hinge_identity actualStar
end
end SAQG.Sections.Gravity.AffineStar

namespace SAQG.Sections.Gravity.AffineStar
open SAQG.Gravity SAQG.Sections.Gravity MeasureTheory Set
noncomputable section

def allocatedWeight (p : Bool) : ℝ := if p then 3/4 else 1/4

def weightedActualCollar (p : Bool) (r : Bool×Bool) : CollarTest AreaChart where
  width := (realCollar r).width
  positive_width := (realCollar r).positive_width
  measure := properArea
  φ := fun x t => allocatedWeight p * (realCollar r).φ x t
  dφ := fun x t => allocatedWeight p * (realCollar r).dφ x t
  deriv := fun x t ht => ((realCollar r).deriv x t ht).const_mul _
  integrable := fun x => ((realCollar r).integrable x).const_mul _
  farZero := by intro y; rw [(realCollar r).farZero y,mul_zero]

theorem weighted_actual_trace (p : Bool) (r : Bool×Bool) :
    (weightedActualCollar p r).hingeIntegral=allocatedWeight p * realHinge := by
  unfold CollarTest.hingeIntegral weightedActualCollar
  rw [integral_const_mul]
  exact congrArg (fun z : ℝ => allocatedWeight p*z) (real_collar_trace r)

def actualPatch (p : Bool) : AnalyticLinearStar (T:=Bool×Bool) (H:=Unit) (X:=AreaChart) where
  facets := actualStar.facets
  hinges := actualStar.hinges
  side := actualStar.side
  future := actualStar.future
  past := actualStar.past
  tangential := actualStar.tangential
  collar := fun r _ => weightedActualCollar p r
  hingeMeasure := fun _ => allocatedWeight p*realHinge
  commonTrace := fun r _ => weighted_actual_trace p r
  incidence := actualStar.incidence
  zeroOutside := actualStar.zeroOutside

theorem profile_integrable : Integrable profile properArea := by
  have c : Continuous profile := by unfold profile; fun_prop
  have kc : IsCompact areaBox := isCompact_Icc.prod isCompact_Icc
  have hi : Integrable profile (volume.restrict areaBox) := c.continuousOn.integrableOn_compact kc
  exact hi.smul_measure (by simp)

def selectedAngle (r : Bool×Bool) :=
  crossingGluing (1/2:ℝ) (actualStar.side r ()) (actualStar.future r ()) (actualStar.past r ())

private theorem unchanged_frame_loop (xs : List (Bool×Bool)) :
    GaugePath selectedAngle selectedAngle xs 0 0 := by
  induction xs with
  | nil => exact GaugePath.nil _
  | cons x xs ih => exact GaugePath.cons (by ring) ih

/-- Two exact partial tests on the same actual proper-area rectangle. The
reference boost is computed from the approved local metric construction,
never designated by making the sum agree. -/
def actualPartition : PartitionedStar Bool (Bool×Bool) Unit AreaChart AreaChart where
  charts := [false,true]
  chartsNoDup := by decide
  facets := actualStar.facets
  hinges := actualStar.hinges
  hingesNoDup := by simp [actualStar]
  patch := actualPatch
  sameFacets := by intro p; rfl
  sameHinges := by intro p; rfl
  targetArea := fun _ => properArea
  test := fun _ => profile
  χ := fun p _ _ => allocatedWeight p
  unity := by intro h; filter_upwards [] with y; norm_num [tot,allocatedWeight]
  testIntegrable := fun p _ => profile_integrable.const_mul (allocatedWeight p)
  patchTrace := fun p _ => (integral_const_mul _ _).symm
  referenceAngle := fun _ => selectedAngle
  gauge := by intro p h; cases h; exact ⟨0,unchanged_frame_loop _⟩

theorem actual_partition_jump :
    tot actualPartition.charts (fun p => tot (actualPatch p).facets (actualPatch p).curvatureFacet) =
      tot actualStar.hinges actualPartition.flatTerm :=
  partitioned_flat_identity actualPartition

end
end SAQG.Sections.Gravity.AffineStar
