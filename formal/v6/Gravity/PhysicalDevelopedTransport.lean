import Gravity.PhysicalDevelopedPlane

/-! First-order metric gluing in one physical developed normal plane.
A local rest axis is oriented by the sign of its projection onto the common
spacelike axis. The transition is the unique boost matching the geometrical
ray in two actual metric frames, and is then compared to the flux. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes SAQG.Gravity
open scoped BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 700000

structure PhysicalNormalPlane where
  triangle : ProperParam 2
  n : Coord
  m : Coord
  nn : flatPair n n= -1
  mm : flatPair m m=1
  nm : flatPair n m=0
  future : 0<d4 n tilt
  ntri : ∀ u, flatPair n (triangle.tangent u)=0
  mtri : ∀ u, flatPair m (triangle.tangent u)=0
  complete : ∀ x, flatPair n x=0 → flatPair m x=0 →
    (∀ u, flatPair x (triangle.tangent u)=0) → x=0

def PhysicalNormalPlane.ofIncidence (A : AdjacentSpacelikeFacet) (i : TriangleLabel) :
    PhysicalNormalPlane :=
  ⟨_,_,_,A.normalUnit,A.conormal_unit i,A.normal_conormal i,A.normalFuture,
    A.normal_triangle i,A.conormal_triangle i,A.normal_triangle_complete i⟩

def PhysicalNormalPlane.coordinate (P : PhysicalNormalPlane) (x : Coord) : NVec ℝ :=
  ⟨-flatPair P.n x,flatPair P.m x⟩

def PhysicalNormalPlane.physical (P : PhysicalNormalPlane) (v : NVec ℝ) : Coord :=
  v.time • P.n + v.axis • P.m

theorem PhysicalNormalPlane.physical_pair (P : PhysicalNormalPlane) (v w : NVec ℝ) :
    flatPair (P.physical v) (P.physical w)=eta v w := by
  have hm : flatPair P.m P.n=0 := (flatPair_comm _ _).trans P.nm
  simp only [PhysicalNormalPlane.physical,map_add,LinearMap.add_apply,map_smul,
    LinearMap.smul_apply,P.nn,P.mm,P.nm,hm,eta,smul_eq_mul]
  ring

theorem PhysicalNormalPlane.physical_coordinate (P : PhysicalNormalPlane) (x : Coord)
    (hx : ∀ u, flatPair x (P.triangle.tangent u)=0) :
    P.physical (P.coordinate x)=x := by
  have hm : flatPair P.m P.n=0 := (flatPair_comm _ _).trans P.nm
  apply sub_eq_zero.mp
  apply P.complete
  · simp [PhysicalNormalPlane.coordinate,PhysicalNormalPlane.physical,←flatPair_apply,P.nn,P.nm]
  · simp [PhysicalNormalPlane.coordinate,PhysicalNormalPlane.physical,←flatPair_apply,hm,P.mm]
  · intro u
    simp only [PhysicalNormalPlane.physical,map_sub,LinearMap.sub_apply,map_add,LinearMap.add_apply,
      map_smul,LinearMap.smul_apply,P.ntri,P.mtri,hx,smul_zero,add_zero,sub_self]

theorem future_timelike_pair_neg (x y : Coord) (hx : d4 x tilt>0) (hy : d4 y tilt>0)
    (nx : flatPair x x<0) (ny : flatPair y y<0) : flatPair x y<0 := by
  let c : ℝ := 1001/85000
  have hc : 0<c := by norm_num [c]
  change d4 x x-c*d4 x tilt*d4 x tilt<0 at nx
  change d4 y y-c*d4 y tilt*d4 y tilt<0 at ny
  change d4 x y-c*d4 x tilt*d4 y tilt<0
  have ax : d4 x x < c*d4 x tilt*d4 x tilt := by linarith
  have ay : d4 y y < c*d4 y tilt*d4 y tilt := by linarith
  have hab : d4 x x*d4 y y < c*d4 x tilt*d4 x tilt*(c*d4 y tilt*d4 y tilt) :=
    (mul_le_mul_of_nonneg_left ay.le (d4_sq_nonneg x)).trans_lt
      (mul_lt_mul_of_pos_right ax (mul_pos (mul_pos hc hy) hy))
  have hs := (d4_cauchy x y).trans_lt hab
  by_contra hh
  have hr : c*d4 x tilt*d4 y tilt≤d4 x y := by linarith
  have ha : 0≤c*d4 x tilt*d4 y tilt := (mul_pos (mul_pos hc hx) hy).le
  have hp := mul_le_mul hr hr ha (ha.trans hr)
  nlinarith

def PhysicalNormalPlane.metric (P : PhysicalNormalPlane) (S : AffineCell)
    (p : Coord → EdgeMetric Coord) : MetricJet ℝ :=
    ⟨interpBilinear S p P.n P.n,interpBilinear S p P.n P.m,interpBilinear S p P.m P.m⟩

theorem PhysicalNormalPlane.metric_pair (P : PhysicalNormalPlane) (S : AffineCell)
    (p : Coord → EdgeMetric Coord) (v w : NVec ℝ) :
    perturb (P.metric S p) v w=interpBilinear S p (P.physical v) (P.physical w) := by
  simp only [PhysicalNormalPlane.metric,PhysicalNormalPlane.physical,perturb,
    map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [interpBilinear_symm S p P.m P.n]
  ring

structure PlaneIncidence (P : PhysicalNormalPlane) where
  A : AdjacentSpacelikeFacet
  i : TriangleLabel
  perm : Equiv.Perm (Option (Fin 2))
  vertices : ∀ j, (A.facet.triangleProperParam i).vertex j=P.triangle.vertex (perm j)

def PlaneIncidence.conormal {P : PhysicalNormalPlane} (X : PlaneIncidence P) : Coord :=
  X.A.facet.triangleConormal X.i

theorem PlaneIncidence.normal_coordinates {P : PhysicalNormalPlane} (X : PlaneIncidence P) :
    P.physical (P.coordinate X.A.normal)=X.A.normal := by
  apply P.physical_coordinate
  exact (properPlane_match _ _ X.perm X.vertices _).mpr (X.A.normal_triangle X.i)

theorem PlaneIncidence.conormal_coordinates {P : PhysicalNormalPlane} (X : PlaneIncidence P) :
    P.physical (P.coordinate X.conormal)=X.conormal := by
  apply P.physical_coordinate
  exact (properPlane_match _ _ X.perm X.vertices _).mpr (X.A.conormal_triangle X.i)

theorem PlaneIncidence.conormal_axis_ne_zero {P : PhysicalNormalPlane} (X : PlaneIncidence P) :
    (P.coordinate X.conormal).axis≠0 := by
  have h := P.physical_pair (P.coordinate X.conormal) (P.coordinate X.conormal)
  rw [X.conormal_coordinates] at h
  have hunit : flatPair X.conormal X.conormal=1 := X.A.conormal_unit X.i
  rw [hunit] at h
  intro hz
  unfold eta at h
  rw [hz] at h
  nlinarith [sq_nonneg (P.coordinate X.conormal).time]

/-- The actual outward conormal points *toward* the hinge. A positive
conormal has a leftward ray, and conversely. -/
def PlaneIncidence.side {P : PhysicalNormalPlane} (X : PlaneIncidence P) : Side :=
  if 0<(P.coordinate X.conormal).axis then .left else .right

def PlaneIncidence.axis {P : PhysicalNormalPlane} (X : PlaneIncidence P) : Coord :=
  adaptedTriangleAxis X.side X.conormal

def PlaneIncidence.ray {P : PhysicalNormalPlane} (X : PlaneIncidence P) : NVec ℝ :=
  P.coordinate X.axis

theorem PlaneIncidence.axis_coordinates {P : PhysicalNormalPlane} (X : PlaneIncidence P) :
    P.physical X.ray=X.axis := by
  have H := (properPlane_match _ _ X.perm X.vertices X.conormal).mpr (X.A.conormal_triangle X.i)
  apply P.physical_coordinate
  intro u
  unfold PlaneIncidence.axis adaptedTriangleAxis
  cases X.side <;> simp [←flatPair_apply,H u]

theorem PlaneIncidence.ray_future_axis {P : PhysicalNormalPlane} (X : PlaneIncidence P) :
    0<X.ray.axis := by
  unfold PlaneIncidence.ray PlaneIncidence.axis PlaneIncidence.side
  split
  · assumption
  · change 0<flatPair P.m (-X.conormal)
    rw [map_neg,neg_pos]
    exact lt_of_le_of_ne (le_of_not_gt ‹¬ 0<(P.coordinate X.conormal).axis›)
      X.conormal_axis_ne_zero

theorem PlaneIncidence.ray_unit {P : PhysicalNormalPlane} (X : PlaneIncidence P) :
    eta X.ray X.ray=1 := by
  rw [←P.physical_pair,X.axis_coordinates]
  unfold PlaneIncidence.axis adaptedTriangleAxis
  cases X.side <;> simp [←flatPair_apply,X.A.conormal_unit X.i,PlaneIncidence.conormal]

theorem PlaneIncidence.ray_swap {P : PhysicalNormalPlane} (X : PlaneIncidence P) :
    P.physical (normalSwap X.ray)=X.A.normal := by
  let w := P.coordinate X.A.normal
  let v := X.ray
  have hw : P.physical w=X.A.normal := X.normal_coordinates
  have hv : P.physical v=X.axis := X.axis_coordinates
  have hww := P.physical_pair w w
  rw [hw,flatPair_apply,X.A.normalUnit] at hww
  have hvv : eta v v=1 := X.ray_unit
  have hwv := P.physical_pair w v
  rw [hw,hv] at hwv
  have h0 : flatPair X.A.normal X.axis=0 := by
    unfold PlaneIncidence.axis adaptedTriangleAxis
    cases X.side <;> simp [←flatPair_apply,X.A.normal_conormal X.i,PlaneIncidence.conormal]
  rw [h0] at hwv
  have ht : 0<w.time := by
    change 0< -flatPair P.n X.A.normal
    rw [neg_pos]
    exact future_timelike_pair_neg _ _ P.future X.A.normalFuture (show flatPair P.n P.n<0 by rw [P.nn]; norm_num)
      (show flatPair X.A.normal X.A.normal<0 by
        change lorentz _ _<0
        rw [X.A.normalUnit]
        norm_num)
  have hx : 0<v.axis := X.ray_future_axis
  have h1 : w.time*w.time-w.axis*w.axis=1 := by unfold eta at hww; linarith
  have h2 : v.axis*v.axis-v.time*v.time=1 := by unfold eta at hvv; linarith
  have h3 : w.axis*v.axis=w.time*v.time := by unfold eta at hwv; linarith
  have h4 := congrArg (fun s : ℝ => s*s) h3
  have h5 : w.time*w.time=v.axis*v.axis := by
    linear_combination v.axis^2*h1-w.time^2*h2+h4
  have ht' : w.time=v.axis := (mul_self_inj_of_nonneg ht.le hx.le).mp h5
  have hx' : w.axis=v.time := by
    rw [ht',mul_comm v.axis v.time] at h3
    exact mul_right_cancel₀ hx.ne' h3
  have he : normalSwap v=w := by
    change (⟨v.axis,v.time⟩ : NVec ℝ) = ⟨w.time,w.axis⟩
    rw [ht',hx']
  exact (congrArg P.physical he).trans hw

def PlaneIncidence.before {P : PhysicalNormalPlane} (X : PlaneIncidence P) : AffineCell :=
  match X.side with | .left => X.A.past | .right => X.A.future

def PlaneIncidence.after {P : PhysicalNormalPlane} (X : PlaneIncidence P) : AffineCell :=
  match X.side with | .left => X.A.future | .right => X.A.past

theorem PlaneIncidence.axis_tangent {P : PhysicalNormalPlane} (X : PlaneIncidence P) :
    ∃ u, X.A.facet.tangent u=X.axis := by
  let F := X.A.lowerChart X.i
  let k := lowerLabel X.i
  let u : Ref 3 := (-(Real.sqrt (F.gram.det*(F.lowerGram k).det))⁻¹) • F.cofactor k
  have h : F.tangent u=X.conormal := by
    rw [PlaneIncidence.conormal,X.A.conormal_is_lower]
    simp only [u,F,k,map_smul,SpacelikeAffineFacet.outwardLower]
  have h' : ∃ v, X.A.facet.tangent v=(X.A.lowerChart X.i).tangent u := by
    cases X.i with
    | none => exact ⟨rebaseLinear (capSwap 0) u,rfl⟩
    | some j => exact ⟨u,rfl⟩
  obtain ⟨w,hw⟩ := h'
  have hfinal : X.A.facet.tangent w=X.conormal := hw.trans h
  unfold PlaneIncidence.axis adaptedTriangleAxis
  cases X.side with
  | left => exact ⟨w,hfinal⟩
  | right => exact ⟨-w,by rw [map_neg,hfinal]⟩

theorem PlaneIncidence.trace_match {P : PhysicalNormalPlane} (X : PlaneIncidence P)
    (p : Coord → EdgeMetric Coord) :
    perturb (P.metric X.before p) X.ray X.ray=perturb (P.metric X.after p) X.ray X.ray := by
  simp only [P.metric_pair,X.axis_coordinates]
  obtain ⟨u,hu⟩ := X.axis_tangent
  rw [←hu]
  have H := X.A.tangential_jump_zero p u u
  unfold PlaneIncidence.before PlaneIncidence.after
  cases X.side with
  | left => exact H.symm
  | right => exact H

theorem PlaneIncidence.transitionExistsUnique {P : PhysicalNormalPlane} (X : PlaneIncidence P)
    (p : Coord → EdgeMetric Coord) :
    ∃! b, matchesRay (P.metric X.before p) (P.metric X.after p) X.ray b :=
  matchesRay_existsUnique _ _ _ X.ray_unit (X.trace_match p)

def PlaneIncidence.transition {P : PhysicalNormalPlane} (X : PlaneIncidence P)
    (p : Coord → EdgeMetric Coord) : ℝ := Classical.choose (X.transitionExistsUnique p)

theorem PlaneIncidence.transition_matches {P : PhysicalNormalPlane} (X : PlaneIncidence P)
    (p : Coord → EdgeMetric Coord) :
    matchesRay (P.metric X.before p) (P.metric X.after p) X.ray (X.transition p) :=
  (Classical.choose_spec (X.transitionExistsUnique p)).1

theorem PlaneIncidence.transition_physical_jump {P : PhysicalNormalPlane} (X : PlaneIncidence P)
    (p : Coord → EdgeMetric Coord) : 2*(-X.transition p)=X.A.jumpForm p X.conormal := by
  have he := (matchesRay_iff _ _ _ _ X.ray_unit (X.trace_match p)).mp (X.transition_matches p)
  rw [he]
  simp only [P.metric_pair,X.ray_swap,X.axis_coordinates]
  unfold PlaneIncidence.before PlaneIncidence.after PlaneIncidence.axis adaptedTriangleAxis
  cases X.side <;> simp [AdjacentSpacelikeFacet.jumpForm,LinearMap.sub_apply,map_neg] <;> ring

theorem PlaneIncidence.transition_eq_registered {P : PhysicalNormalPlane} (X : PlaneIncidence P)
    (p : Coord → EdgeMetric Coord) :
    X.transition p=crossingGluing (1/2) X.side (X.A.incidenceJet p X.side X.i X.A.future)
      (X.A.incidenceJet p X.side X.i X.A.past) := by
  have h := X.transition_physical_jump p
  have h' := X.A.signed_triangle_crossing p X.side X.i
  unfold PlaneIncidence.conormal at h
  linarith

end
end SAQG.Sections.Gravity.ReggeInterpolation
