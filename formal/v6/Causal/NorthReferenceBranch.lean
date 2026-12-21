import Causal.TentFacetHolonomy
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! One exact strict reference for the actual source north ring and its
common open independent-length neighborhood. These are the paper's
equilateral shell vertices expressed in the oblique spatial basis
(E₁,E₂,U); E₃=−E₁−E₂, V=−U. Thus Q below is the same Euclidean metric
as in the source, not a different shell or a numerical approximation.
We choose x=1, y=2, R=1 and rank-one tilt Q−α w⊗w. -/
namespace SAQG.Causal.FacetTransport
open FixedFacet Filter
open scoped Topology
noncomputable section

def referenceAlpha (K : Type*) [Field K] : K := 49909/500000000

def obliqueReferencePoint (K : Type*) [Field K] :
    TentVertex → K×K×K×K
  | .old => (1,0,0,0)
  | .new => (2,0,0,0)
  | .shell .U => (0,0,0,1)
  | .shell .V => (0,0,0,-1)
  | .shell .E₁ => (0,1,0,0)
  | .shell .E₂ => (0,0,1,0)
  | .shell .E₃ => (0,-1,-1,0)

def obliqueEuclidean {K : Type*} [Field K] (u v : K×K×K×K) : K :=
  u.1*v.1+u.2.1*v.2.1+u.2.2.1*v.2.2.1+u.2.2.2*v.2.2.2-
    (u.2.1*v.2.2.1+u.2.2.1*v.2.1)/2

def referenceTiltForm {K : Type*} [Field K] (u : K×K×K×K) : K :=
  100*u.1+u.2.1+2*u.2.2.1+3*u.2.2.2

def referenceMetric {K : Type*} [Field K] (u v : K×K×K×K) : K :=
  obliqueEuclidean u v-referenceAlpha K*referenceTiltForm u*referenceTiltForm v

def referenceSquared (K : Type*) [Field K] (i j : TentVertex) : K :=
  let u := obliqueReferencePoint K i
  let v := obliqueReferencePoint K j
  let d := (u.1-v.1,u.2.1-v.2.1,u.2.2.1-v.2.2.1,u.2.2.2-v.2.2.2)
  referenceMetric d d

theorem reference_cartesian_oblique_same_metric (u v : ℝ×ℝ×ℝ×ℝ) :
    let f := fun p : ℝ×ℝ×ℝ×ℝ =>
      (p.1,p.2.1-p.2.2.1/2,Real.sqrt 3*p.2.2.1/2,p.2.2.2)
    let w := fun p : ℝ×ℝ×ℝ×ℝ =>
      100*p.1+p.2.1+(5/Real.sqrt 3)*p.2.2.1+3*p.2.2.2
    referenceMetric u v =
      (f u).1*(f v).1+(f u).2.1*(f v).2.1+(f u).2.2.1*(f v).2.2.1+
        (f u).2.2.2*(f v).2.2.2 - referenceAlpha ℝ*w (f u)*w (f v) := by
  dsimp only
  have hd : √(3:ℝ)≠0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have h3 : (√(3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  have hq : (5/√(3:ℝ))*(√(3:ℝ)/2)=5/2 := by field_simp [hd]
  simp only [referenceMetric,obliqueEuclidean,referenceTiltForm]
  have e (p : ℝ×ℝ×ℝ×ℝ) :
      100*p.1+(p.2.1-p.2.2.1/2)+5/√(3:ℝ)*(√(3:ℝ)*p.2.2.1/2)+3*p.2.2.2 =
        100*p.1+p.2.1+2*p.2.2.1+3*p.2.2.2 := by
    rw [show (5/√(3:ℝ))*(√(3:ℝ)*p.2.2.1/2) =
      ((5/√(3:ℝ))*(√(3:ℝ)/2))*p.2.2.1 by ring,hq]
    ring
  rw [e u,e v]
  nlinarith [congrArg (fun z : ℝ => z*u.2.2.1*v.2.2.1) h3]

def normalizedReferenceLambda : ℚ := referenceAlpha ℚ*(30055/3)

theorem reference_is_tilted_lorentzian_with_spacelike_tip :
    1<normalizedReferenceLambda ∧
      0<referenceSquared ℚ .old .new ∧
      referenceAlpha ℚ*(55/3)<1 ∧
      (55:ℚ)/30055 < 1/500 := by
  norm_num [normalizedReferenceLambda,referenceSquared,referenceMetric,referenceAlpha,
    obliqueReferencePoint,obliqueEuclidean,referenceTiltForm]

structure LDLData (K : Type*) where
  g00 : K
  g01 : K
  g02 : K
  g03 : K
  g11 : K
  g12 : K
  g13 : K
  g22 : K
  g23 : K
  g33 : K

namespace LDLData
variable {K : Type*} [Field K]
def p0 (D : LDLData K) : K := D.g00
def p1 (D : LDLData K) : K := D.g11-D.g01^2/D.p0
def n12 (D : LDLData K) : K := D.g12-D.g01*D.g02/D.p0
def n13 (D : LDLData K) : K := D.g13-D.g01*D.g03/D.p0
def p2 (D : LDLData K) : K := D.g22-D.g02^2/D.p0-D.n12^2/D.p1
def n23 (D : LDLData K) : K := D.g23-D.g02*D.g03/D.p0-D.n12*D.n13/D.p1
def p3 (D : LDLData K) : K := D.g33-D.g03^2/D.p0-D.n13^2/D.p1-D.n23^2/D.p2

def fromSq (sq : Fin 5 → Fin 5 → K) : LDLData K :=
  let g (i j : Fin 4) := (sq 0 i.succ+sq 0 j.succ-sq i.succ j.succ)/2
  ⟨g 0 0,g 0 1,g 0 2,g 0 3,g 1 1,g 1 2,g 1 3,g 2 2,g 2 3,g 3 3⟩

def ofLorentz (G : LorentzGram) : LDLData ℝ :=
  ⟨G.spatial.g00,G.spatial.g01,G.spatial.g02,G.g03,G.spatial.g11,G.spatial.g12,
    G.g13,G.spatial.g22,G.g23,G.g33⟩

def toReal (D : LDLData ℚ) : LDLData ℝ :=
  ⟨D.g00,D.g01,D.g02,D.g03,D.g11,D.g12,D.g13,D.g22,D.g23,D.g33⟩

theorem casts_pivots (D : LDLData ℚ) :
    (D.p0 : ℝ)=D.toReal.p0 ∧ (D.p1 : ℝ)=D.toReal.p1 ∧
    (D.p2 : ℝ)=D.toReal.p2 ∧ (D.p3 : ℝ)=D.toReal.p3 := by
  simp [toReal,p0,p1,p2,p3,n12,n13,n23]

theorem fromSq_cast (sq : Fin 5 → Fin 5 → ℚ) :
    ofLorentz (LorentzGram.fromSquaredEdges (fun i j => (sq i j : ℝ))) = (fromSq sq).toReal := by
  simp [ofLorentz,LorentzGram.fromSquaredEdges,edgeEntry,fromSq,toReal]

end LDLData

theorem strict_and_normal_coordinates_from_ldl (G : LorentzGram)
    (H0 : 0<(LDLData.ofLorentz G).p0) (H1 : 0<(LDLData.ofLorentz G).p1)
    (H2 : 0<(LDLData.ofLorentz G).p2) (H3 : (LDLData.ofLorentz G).p3<0) :
    G.Strict ∧ G.spatial.f^2=(LDLData.ofLorentz G).p2 ∧
      G.w=(LDLData.ofLorentz G).n23/G.spatial.f ∧ G.timePivot= -(LDLData.ofLorentz G).p3 := by
  let P := LDLData.ofLorentz G
  change 0<G.spatial.g00 at H0
  have a2 : G.spatial.a^2=P.p0 := Real.sq_sqrt H0.le
  have b2 : G.spatial.b^2=G.spatial.g01^2/P.p0 := by
    rw [SpatialGram.b,div_pow,a2]
  have d2 : G.spatial.d^2=G.spatial.g02^2/P.p0 := by
    rw [SpatialGram.d,div_pow,a2]
  have bd : G.spatial.b*G.spatial.d=G.spatial.g01*G.spatial.g02/P.p0 := by
    rw [SpatialGram.b,SpatialGram.d,div_mul_div_comm,←pow_two,a2]
  have h1 : G.spatial.pivot1=P.p1 := by rw [SpatialGram.pivot1,b2]; rfl
  have c2 : G.spatial.c^2=P.p1 := by
    unfold SpatialGram.c
    rw [h1,Real.sq_sqrt H1.le]
  have eEq : G.spatial.e=P.n12/G.spatial.c := by rw [SpatialGram.e,bd]; rfl
  have e2 : G.spatial.e^2=P.n12^2/P.p1 := by rw [eEq,div_pow,c2]
  have h2 : G.spatial.pivot2=P.p2 := by rw [SpatialGram.pivot2,d2,e2]; rfl
  have f2 : G.spatial.f^2=P.p2 := by
    unfold SpatialGram.f
    rw [h2,Real.sq_sqrt H2.le]
  have u2 : G.u^2=G.g03^2/P.p0 := by rw [LorentzGram.u,div_pow,a2]
  have bu : G.spatial.b*G.u=G.spatial.g01*G.g03/P.p0 := by
    rw [SpatialGram.b,LorentzGram.u,div_mul_div_comm,←pow_two,a2]
  have du : G.spatial.d*G.u=G.spatial.g02*G.g03/P.p0 := by
    rw [SpatialGram.d,LorentzGram.u,div_mul_div_comm,←pow_two,a2]
  have vEq : G.v=P.n13/G.spatial.c := by rw [LorentzGram.v,bu]; rfl
  have v2 : G.v^2=P.n13^2/P.p1 := by rw [vEq,div_pow,c2]
  have ev : G.spatial.e*G.v=P.n12*P.n13/P.p1 := by
    rw [eEq,vEq,div_mul_div_comm,←pow_two,c2]
  have wEq : G.w=P.n23/G.spatial.f := by rw [LorentzGram.w,du,ev]; rfl
  have w2 : G.w^2=P.n23^2/P.p2 := by rw [wEq,div_pow,f2]
  have h3 : G.timePivot= -P.p3 := by
    rw [LorentzGram.timePivot,u2,v2,w2]
    unfold LDLData.p3
    have e : P.g03=G.g03 := rfl
    have e' : P.g33=G.g33 := rfl
    rw [e,e']
    ring
  exact ⟨⟨⟨H0,h1.symm ▸ H1,h2.symm ▸ H2⟩,h3.symm ▸ neg_pos.mpr H3⟩,f2,wEq,h3⟩

theorem strict_from_rational_ldl_pivots (G : LorentzGram)
    (H0 : 0<(LDLData.ofLorentz G).p0) (H1 : 0<(LDLData.ofLorentz G).p1)
    (H2 : 0<(LDLData.ofLorentz G).p2) (H3 : (LDLData.ofLorentz G).p3<0) : G.Strict :=
  (strict_and_normal_coordinates_from_ldl G H0 H1 H2 H3).1

def referenceNorthSquared (k : Fin 3) (side : Bool) (i j : Fin 5) : ℚ :=
  referenceSquared ℚ (northSharedMark k side i) (northSharedMark k side j)

/-- All six native north-facet chart markings, meaning both presentations
of each of the three internal faces. Every sign is checked exactly over
the rationals, including the negative fourth Schur pivot. -/
theorem strict_reference_north_rational (k : Fin 3) (side : Bool) :
    let D := LDLData.fromSq (referenceNorthSquared k side)
    0<D.p0 ∧ 0<D.p1 ∧ 0<D.p2 ∧ D.p3<0 := by
  fin_cases k <;> cases side <;>
    norm_num [referenceNorthSquared,northSharedMark,northEquator,referenceSquared,referenceMetric,
      referenceAlpha,obliqueReferencePoint,obliqueEuclidean,referenceTiltForm,LDLData.fromSq,
      LDLData.p0,LDLData.p1,LDLData.p2,LDLData.p3,LDLData.n12,LDLData.n13,LDLData.n23]

theorem strict_reference_north_real (k : Fin 3) (side : Bool) :
    (LorentzGram.fromSquaredEdges
      (fun i j => (referenceNorthSquared k side i j : ℝ))).Strict := by
  let D := LDLData.fromSq (referenceNorthSquared k side)
  have h := strict_reference_north_rational k side
  change 0<D.p0 ∧ 0<D.p1 ∧ 0<D.p2 ∧ D.p3<0 at h
  have g := LDLData.fromSq_cast (referenceNorthSquared k side)
  have ⟨e0,e1,e2,e3⟩ := D.casts_pivots
  apply strict_from_rational_ldl_pivots
  · rw [g,←e0]
    exact_mod_cast h.1
  · rw [g,←e1]
    exact_mod_cast h.2.1
  · rw [g,←e2]
    exact_mod_cast h.2.2.1
  · rw [g,←e3]
    exact_mod_cast h.2.2.2


/-- Source tilts are measured by the six actual shell support functionals.
With the unnormalized dual tilt above the north slopes are 1,−1,9 and
the south slopes −5,−7,3; future crossing of a cap is strict for 1≤p≤2. -/
def referenceFaceSlope (c : Bool) (k : Fin 3) : ℚ :=
  -2*(if k=0 then 1 else if k=1 then 2 else -3)+(if c then 3 else -3)

theorem reference_facet_clock_distinct (c d : Bool) (k m : Fin 3) :
    referenceFaceSlope c k=referenceFaceSlope d m ↔ c=d ∧ k=m := by
  cases c <;> cases d <;> fin_cases k <;> fin_cases m <;> norm_num [referenceFaceSlope]

theorem reference_cap_clock_margin (c : Bool) (k : Fin 3) (p : ℚ) (hp : 1≤p) (hp' : p≤2) :
    0<100+p*referenceFaceSlope c k := by
  cases c <;> fin_cases k <;> norm_num [referenceFaceSlope] <;> linarith

abbrev NorthLengthVariation := Fin 11 → ℝ

def oldLengthSlot : Link→Fin 11
  | .E₁ => 1
  | .E₂ => 2
  | .E₃ => 3
  | .U => 4
  | .V => 5

def newLengthSlot : Link→Fin 11
  | .E₁ => 6
  | .E₂ => 7
  | .E₃ => 8
  | .U => 9
  | .V => 10

def northLengthChange (d : NorthLengthVariation) : TentVertex→TentVertex→ℝ
  | .old,.new | .new,.old => d 0
  | .old,.shell i | .shell i,.old => d (oldLengthSlot i)
  | .new,.shell i | .shell i,.new => d (newLengthSlot i)
  | _,_ => 0

def referenceVaried (d : NorthLengthVariation) (i j : TentVertex) : ℝ :=
  (referenceSquared ℚ i j : ℝ)+northLengthChange d i j

theorem zero_variation_is_registered_reference (i j : TentVertex) :
    referenceVaried 0 i j=(referenceSquared ℚ i j : ℝ) := by
  cases i <;> cases j <;> simp [referenceVaried,northLengthChange]

theorem varying_fixes_shell (d : NorthLengthVariation) (i j : Link) :
    referenceVaried d (.shell i) (.shell j)= (referenceSquared ℚ (.shell i) (.shell j) : ℝ) := by
  simp [referenceVaried,northLengthChange]

theorem varied_squared_length_continuous (i j : TentVertex) :
    Continuous (fun d => referenceVaried d i j) := by
  unfold referenceVaried
  apply continuous_const.add
  cases i <;> cases j <;> first | exact continuous_const | exact continuous_apply _

def referenceNorthChart (d : NorthLengthVariation) (k : Fin 3) (side : Bool) : LorentzGram :=
  LorentzGram.fromSquaredEdges (northMarkedLengths (referenceVaried d) k side)

/-- In a canonical cell chart based at the outgoing marked tetrahedron,
the other radially projected shell vertex has normal coordinates
(time, w). Its Lorentz square is the second diagonal entry of the
two-plane Schur complement, not the full simplex Schur pivot. -/
def LDLData.otherRaySq {K : Type*} [Field K] (P : LDLData K) : K :=
  P.g33-P.g03^2/P.p0-P.n13^2/P.p1

def referenceNorthPivots (d : NorthLengthVariation) (k : Fin 3) (side : Bool) : LDLData ℝ :=
  LDLData.ofLorentz (referenceNorthChart d k side)

abbrev StrictPivots (D : LDLData ℝ) : Prop := 0<D.p0 ∧ 0<D.p1 ∧ 0<D.p2 ∧ D.p3<0

theorem reference_real_pivots (k : Fin 3) (side : Bool) :
    StrictPivots (referenceNorthPivots 0 k side) := by
  have e : northMarkedLengths (referenceVaried 0) k side =
      fun i j => (referenceNorthSquared k side i j : ℝ) := by
    funext i j
    exact zero_variation_is_registered_reference _ _
  unfold referenceNorthPivots referenceNorthChart
  rw [e,LDLData.fromSq_cast]
  let D := LDLData.fromSq (referenceNorthSquared k side)
  have h := strict_reference_north_rational k side
  change 0<D.p0 ∧ 0<D.p1 ∧ 0<D.p2 ∧ D.p3<0 at h
  have ⟨e0,e1,e2,e3⟩ := D.casts_pivots
  change 0<D.toReal.p0 ∧ 0<D.toReal.p1 ∧ 0<D.toReal.p2 ∧ D.toReal.p3<0
  rw [←e0,←e1,←e2,←e3]
  exact_mod_cast h

theorem reference_north_pivot_functions (k : Fin 3) (side : Bool) :
    let P := fun d => referenceNorthPivots d k side
    ContinuousAt (fun d => (P d).p0) 0 ∧ ContinuousAt (fun d => (P d).p1) 0 ∧
      ContinuousAt (fun d => (P d).p2) 0 ∧ ContinuousAt (fun d => (P d).p3) 0 ∧
      ContinuousAt (fun d => (P d).otherRaySq) 0 ∧ ContinuousAt (fun d => (P d).n23) 0 := by
  let P := fun d => referenceNorthPivots d k side
  have gg (i j : Fin 4) : Continuous (fun d =>
      edgeEntry (northMarkedLengths (referenceVaried d) k side) i j) := by
    unfold edgeEntry northMarkedLengths
    exact (((varied_squared_length_continuous _ _).add
      (varied_squared_length_continuous _ _)).sub (varied_squared_length_continuous _ _)).div_const 2
  have g (i j : Fin 4) := (gg i j).continuousAt (x := (0 : NorthLengthVariation))
  have G00 : ContinuousAt (fun d => (P d).p0) 0 := g 0 0
  have G01 : ContinuousAt (fun d => (P d).g01) 0 := g 0 1
  have G02 : ContinuousAt (fun d => (P d).g02) 0 := g 0 2
  have G03 : ContinuousAt (fun d => (P d).g03) 0 := g 0 3
  have G11 : ContinuousAt (fun d => (P d).g11) 0 := g 1 1
  have G12 : ContinuousAt (fun d => (P d).g12) 0 := g 1 2
  have G13 : ContinuousAt (fun d => (P d).g13) 0 := g 1 3
  have G22 : ContinuousAt (fun d => (P d).g22) 0 := g 2 2
  have G23 : ContinuousAt (fun d => (P d).g23) 0 := g 2 3
  have G33 : ContinuousAt (fun d => (P d).g33) 0 := g 3 3
  have h : StrictPivots (P 0) := reference_real_pivots k side
  have H0 := h.1.ne'
  have H1 := h.2.1.ne'
  have H2 := h.2.2.1.ne'
  have P1 : ContinuousAt (fun d => (P d).p1) 0 := G11.sub ((G01.pow 2).div G00 H0)
  have P12 : ContinuousAt (fun d => (P d).n12) 0 := G12.sub ((G01.mul G02).div G00 H0)
  have P13 : ContinuousAt (fun d => (P d).n13) 0 := G13.sub ((G01.mul G03).div G00 H0)
  have P2 : ContinuousAt (fun d => (P d).p2) 0 :=
    (G22.sub ((G02.pow 2).div G00 H0)).sub ((P12.pow 2).div P1 H1)
  have P23 : ContinuousAt (fun d => (P d).n23) 0 :=
    (G23.sub ((G02.mul G03).div G00 H0)).sub ((P12.mul P13).div P1 H1)
  have P3 : ContinuousAt (fun d => (P d).p3) 0 :=
    ((G33.sub ((G03.pow 2).div G00 H0)).sub ((P13.pow 2).div P1 H1)).sub
      ((P23.pow 2).div P2 H2)
  have O : ContinuousAt (fun d => (P d).otherRaySq) 0 :=
    (G33.sub ((G03.pow 2).div G00 H0)).sub ((P13.pow 2).div P1 H1)
  exact ⟨G00,P1,P2,P3,O,P23⟩

theorem one_reference_face_remains_strict (k : Fin 3) (side : Bool) :
    ∀ᶠ d in 𝓝 0, (referenceNorthChart d k side).Strict := by
  obtain ⟨D0,D1,D2,D3,_,_⟩ := reference_north_pivot_functions k side
  have H := reference_real_pivots k side
  filter_upwards [D0.eventually (eventually_gt_nhds H.1),
    D1.eventually (eventually_gt_nhds H.2.1),
    D2.eventually (eventually_gt_nhds H.2.2.1),
    D3.eventually (eventually_lt_nhds H.2.2.2)] with d h0 h1 h2 h3
  exact strict_from_rational_ldl_pivots _ h0 h1 h2 h3

/-- A *single*, open neighborhood in all eleven shared variables is obtained
by finite intersection, and all six actual marked charts are strict there.
This is not a path around the chosen point or a locus of flat developments. -/
theorem reference_ring_common_open_neighborhood :
    ∃ U : Set NorthLengthVariation, IsOpen U ∧ (0 : NorthLengthVariation)∈U ∧
      ∀ d∈U, ∀ k side, (referenceNorthChart d k side).Strict := by
  have h : ∀ᶠ d in 𝓝 0, ∀ ks : Fin 3 × Bool, (referenceNorthChart d ks.1 ks.2).Strict :=
    Filter.eventually_all.2 (fun ks => one_reference_face_remains_strict ks.1 ks.2)
  obtain ⟨U,hsub,ho,hz⟩ := mem_nhds_iff.mp h
  exact ⟨U,ho,hz,fun d hd k c => hsub hd (k,c)⟩


def referencePlaneParity (k : Fin 3) : ℚ := if k=1 then -1 else 1

theorem reference_projected_rays_rational (k : Fin 3) :
    let P := LDLData.fromSq (referenceNorthSquared k false)
    0<P.otherRaySq ∧ 0<P.n23*referencePlaneParity k*referencePlaneParity (k+2) := by
  fin_cases k <;>
    norm_num [referenceNorthSquared,northSharedMark,northEquator,referenceSquared,referenceMetric,
      referenceAlpha,obliqueReferencePoint,obliqueEuclidean,referenceTiltForm,LDLData.fromSq,
      LDLData.p0,LDLData.p1,LDLData.n12,LDLData.n13,LDLData.n23,LDLData.otherRaySq,
      referencePlaneParity]

theorem actual_lorentz_normal_coordinates (G : LorentzGram) (side : Bool)
    (H : StrictPivots (LDLData.ofLorentz G)) :
    let P := LDLData.ofLorentz G
    0<G.spatial.f ∧ G.w*G.spatial.f=P.n23 ∧
      G.w^2-(G.time side)^2=P.otherRaySq := by
  let P := LDLData.ofLorentz G
  obtain ⟨h,ff,ww,tt⟩ := strict_and_normal_coordinates_from_ldl G H.1 H.2.1 H.2.2.1 H.2.2.2
  have hf := (G.spatial.pivot_roots_positive h.facet).2.2
  have tsq0 : (G.time side)^2=G.timePivot := by
    have z := Real.sq_sqrt h.timelike.le
    cases side <;> simp [LorentzGram.time,timeSign,z]
  have tsq : (G.time side)^2= -P.p3 := tsq0.trans tt
  exact ⟨hf,by rw [ww,div_mul_cancel₀ _ hf.ne'],
    by rw [ww,div_pow,ff,tsq]; unfold LDLData.p3 LDLData.otherRaySq; ring⟩

theorem LDLData.cast_otherRaySq (D : LDLData ℚ) :
    (D.otherRaySq:ℝ)=D.toReal.otherRaySq := by
  simp [LDLData.otherRaySq,LDLData.toReal,LDLData.p0,LDLData.p1,LDLData.n13]

theorem LDLData.cast_n23 (D : LDLData ℚ) : (D.n23:ℝ)=D.toReal.n23 := by
  simp [LDLData.n23,LDLData.toReal,LDLData.p0,LDLData.p1,LDLData.n12,LDLData.n13]

theorem LDLData.cast_ray_margins (D : LDLData ℚ) (s t : ℚ)
    (h : 0<D.otherRaySq ∧ 0<D.n23*s*t) :
    0<D.toReal.otherRaySq ∧ 0<D.toReal.n23*(s:ℝ)*(t:ℝ) := by
  rw [←D.cast_otherRaySq,←D.cast_n23]
  refine ⟨Rat.cast_pos.mpr h.1,?_⟩
  have h' : (0:ℝ) < ((D.n23*s*t : ℚ):ℝ) := Rat.cast_pos.mpr h.2
  simpa only [Rat.cast_mul] using h'

set_option maxRecDepth 8000 in
theorem reference_ray_real_pivots (k : Fin 3) :
    let P := referenceNorthPivots 0 k false
    0<P.otherRaySq ∧ 0<P.n23*(referencePlaneParity k : ℝ)*(referencePlaneParity (k+2) : ℝ) := by
  have E : northMarkedLengths (referenceVaried 0) k false =
      fun i j => (referenceNorthSquared k false i j : ℝ) := by
    funext i j
    exact zero_variation_is_registered_reference _ _
  have eq : referenceNorthPivots 0 k false=(LDLData.fromSq (referenceNorthSquared k false)).toReal := by
    unfold referenceNorthPivots referenceNorthChart
    rw [E,LDLData.fromSq_cast]
  dsimp only
  rw [eq]
  exact LDLData.cast_ray_margins _ _ _ (reference_projected_rays_rational k)

theorem measured_ray_from_analytic_branch (G : LorentzGram) (za zb : ℝ)
    (strict : StrictPivots (LDLData.ofLorentz G))
    (ray : 0<(LDLData.ofLorentz G).otherRaySq) (sg : 0<(LDLData.ofLorentz G).n23*za*zb)
    (side : Bool) :
    0<G.spatial.f ∧ 0<G.w^2-(G.time side)^2 ∧ 0<G.w*za*zb := by
  obtain ⟨hf,hw,hn⟩ := actual_lorentz_normal_coordinates G side strict
  refine ⟨hf,?_,?_⟩
  · rw [hn]
    exact ray
  · have s : 0<(G.w*G.spatial.f)*za*zb := by rwa [hw]
    have hs : 0<(G.w*za*zb)*G.spatial.f := by
      convert s using 1
      ring
    exact pos_of_mul_pos_left hs hf.le

theorem reference_chart_has_actual_measured_ray (k : Fin 3) (side : Bool) :
    let G := referenceNorthChart 0 k false
    0<G.spatial.f ∧ 0<G.w^2-(G.time side)^2 ∧
      0<G.w * (referencePlaneParity k : ℝ) * (referencePlaneParity (k+2) : ℝ) :=
  measured_ray_from_analytic_branch (referenceNorthChart 0 k false) _ _ (reference_real_pivots k false)
    (reference_ray_real_pivots k).1 (reference_ray_real_pivots k).2 side

theorem one_reference_measured_ray_keeps_parity (k : Fin 3) :
    ∀ᶠ d in 𝓝 0,
      let P := referenceNorthPivots d k false
      0<P.otherRaySq ∧ 0<P.n23*(referencePlaneParity k : ℝ)*(referencePlaneParity (k+2) : ℝ) := by
  have R := reference_ray_real_pivots k
  have h := reference_north_pivot_functions k false
  have ha : ContinuousAt (fun _ : NorthLengthVariation => (referencePlaneParity k : ℝ)) 0 := continuousAt_const
  have hb : ContinuousAt (fun _ : NorthLengthVariation => (referencePlaneParity (k+2) : ℝ)) 0 := continuousAt_const
  have hf := (h.2.2.2.2.2.mul ha).mul hb
  filter_upwards [h.2.2.2.2.1.eventually (eventually_gt_nhds R.1),
    hf.eventually (eventually_gt_nhds R.2)] with d o p
  exact ⟨o,p⟩

/-- On one actual common neighborhood the whole ring retains its native
strict branch and both projected-ray norms. The same finite orientation
parities computed at reference continue to apply. -/
theorem reference_ring_measured_branch_common_open :
    ∃ U : Set NorthLengthVariation, IsOpen U ∧ (0 : NorthLengthVariation)∈U ∧
    ∀ d∈U, ∀ k, (∀ side, (referenceNorthChart d k side).Strict) ∧
      (∀ side, let G := referenceNorthChart d k false
        0<G.spatial.f ∧ 0<G.w^2-(G.time side)^2 ∧
          0<G.w*(referencePlaneParity k : ℝ)*(referencePlaneParity (k+2) : ℝ)) := by
  have h : ∀ᶠ d in 𝓝 0, ∀ k : Fin 3, (∀ side, (referenceNorthChart d k side).Strict) ∧
      (∀ side, let G := referenceNorthChart d k false
        0<G.spatial.f ∧ 0<G.w^2-(G.time side)^2 ∧
          0<G.w*(referencePlaneParity k : ℝ)*(referencePlaneParity (k+2) : ℝ)) := by
    refine Filter.eventually_all.2 (fun k => ?_)
    have hs : ∀ᶠ d in 𝓝 0, ∀ side : Bool, StrictPivots (referenceNorthPivots d k side) := by
      apply Filter.eventually_all.2
      intro side
      obtain ⟨D0,D1,D2,D3,_,_⟩ := reference_north_pivot_functions k side
      have H := reference_real_pivots k side
      filter_upwards [D0.eventually (eventually_gt_nhds H.1),
        D1.eventually (eventually_gt_nhds H.2.1),
        D2.eventually (eventually_gt_nhds H.2.2.1),
        D3.eventually (eventually_lt_nhds H.2.2.2)] with d h0 h1 h2 h3
      exact ⟨h0,h1,h2,h3⟩
    filter_upwards [hs,one_reference_measured_ray_keeps_parity k] with d strict ray
    refine ⟨fun c => ?_,fun side => ?_⟩
    · obtain ⟨h0,h1,h2,h3⟩ := strict c
      exact strict_from_rational_ldl_pivots _ h0 h1 h2 h3
    · exact measured_ray_from_analytic_branch _ _ _ (strict false) ray.1 ray.2 side
  obtain ⟨U,hsub,ho,hz⟩ := mem_nhds_iff.mp h
  exact ⟨U,ho,hz,fun d hd => hsub hd⟩

#print axioms reference_ring_measured_branch_common_open
#print axioms reference_chart_has_actual_measured_ray

#print axioms reference_ring_common_open_neighborhood

#print axioms reference_cartesian_oblique_same_metric
#print axioms strict_reference_north_rational
#print axioms strict_reference_north_real
end
end SAQG.Causal.FacetTransport

