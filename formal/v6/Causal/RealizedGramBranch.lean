import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An actual local realization of varying tense-squared-length data in the
strict Lorentzian facet branch. The marking is three ordered facet edges,
followed by the nonfacet edge from the same base vertex. The first three
pivots are strictly positive. The last Schur pivot is strictly negative.
These are genuine margin assumptions, not a claim they hold for every
triangulation or for arbitrary finite perturbations. -/
namespace SAQG.Causal.FixedFacet
noncomputable section

structure SpatialGram where
  g00 : ℝ
  g01 : ℝ
  g02 : ℝ
  g11 : ℝ
  g12 : ℝ
  g22 : ℝ

def SpatialGram.a (G : SpatialGram) : ℝ := √G.g00
def SpatialGram.b (G : SpatialGram) : ℝ := G.g01/G.a
def SpatialGram.d (G : SpatialGram) : ℝ := G.g02/G.a
def SpatialGram.pivot1 (G : SpatialGram) : ℝ := G.g11-G.b^2
def SpatialGram.c (G : SpatialGram) : ℝ := √G.pivot1
def SpatialGram.e (G : SpatialGram) : ℝ := (G.g12-G.b*G.d)/G.c
def SpatialGram.pivot2 (G : SpatialGram) : ℝ := G.g22-G.d^2-G.e^2
def SpatialGram.f (G : SpatialGram) : ℝ := √G.pivot2

structure SpatialGram.Strict (G : SpatialGram) : Prop where
  p0 : 0<G.g00
  p1 : 0<G.pivot1
  p2 : 0<G.pivot2

def SpatialGram.spoke0 (G : SpatialGram) : ℝ×ℝ×ℝ := (G.a,0,0)
def SpatialGram.spoke1 (G : SpatialGram) : ℝ×ℝ×ℝ := (G.b,G.c,0)
def SpatialGram.spoke2 (G : SpatialGram) : ℝ×ℝ×ℝ := (G.d,G.e,G.f)

def dot3 (u v : ℝ×ℝ×ℝ) : ℝ := u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2

theorem SpatialGram.pivot_roots_positive (G : SpatialGram) (H : G.Strict) :
    0<G.a ∧ 0<G.c ∧ 0<G.f :=
  ⟨Real.sqrt_pos.2 H.p0,Real.sqrt_pos.2 H.p1,Real.sqrt_pos.2 H.p2⟩

theorem SpatialGram.exact_entries (G : SpatialGram) (H : G.Strict) :
    dot3 G.spoke0 G.spoke0 = G.g00 ∧
    dot3 G.spoke0 G.spoke1 = G.g01 ∧
    dot3 G.spoke0 G.spoke2 = G.g02 ∧
    dot3 G.spoke1 G.spoke1 = G.g11 ∧
    dot3 G.spoke1 G.spoke2 = G.g12 ∧
    dot3 G.spoke2 G.spoke2 = G.g22 := by
  obtain ⟨ha,hc,hf⟩ := G.pivot_roots_positive H
  have ha2 : G.a^2=G.g00 := Real.sq_sqrt H.p0.le
  have hc2 : G.c^2=G.pivot1 := Real.sq_sqrt H.p1.le
  have hf2 : G.f^2=G.pivot2 := Real.sq_sqrt H.p2.le
  have hb : G.a*G.b=G.g01 := mul_div_cancel₀ _ ha.ne'
  have hd : G.a*G.d=G.g02 := mul_div_cancel₀ _ ha.ne'
  have he : G.c*G.e=G.g12-G.b*G.d := mul_div_cancel₀ _ hc.ne'
  unfold pivot1 at hc2
  unfold pivot2 at hf2
  simp only [dot3,spoke0,spoke1,spoke2,zero_mul,mul_zero,add_zero]
  exact ⟨by nlinarith, hb, hd, by nlinarith, by linarith, by nlinarith⟩

/-- This is the determinant of the three actual marked spatial vectors,
whose matrix is upper triangular. In particular the orientation is fixed. -/
theorem SpatialGram.positive_spatial_orientation (G : SpatialGram) (H : G.Strict) :
    0 < G.a*G.c*G.f := by
  obtain ⟨ha,hc,hf⟩ := G.pivot_roots_positive H
  exact mul_pos (mul_pos ha hc) hf

/-- A second chart having the same Gram and the same marking/positive
triangular gauge is forced to be identical. Agreement is proved from the
six real Gram equations, not assumed for the normal or coordinates. -/
theorem SpatialGram.triangular_chart_unique (G : SpatialGram)
    {a b c d e f : ℝ} (ha : 0<a) (hc : 0<c) (hf : 0<f)
    (h00 : a^2=G.g00) (h01 : a*b=G.g01) (h02 : a*d=G.g02)
    (h11 : b^2+c^2=G.g11) (h12 : b*d+c*e=G.g12) (h22 : d^2+e^2+f^2=G.g22) :
    a=G.a ∧ b=G.b ∧ c=G.c ∧ d=G.d ∧ e=G.e ∧ f=G.f := by
  have ea : a=G.a := by rw [SpatialGram.a,←h00,Real.sqrt_sq ha.le]
  have eb : b=G.b := by
    unfold SpatialGram.b
    rw [←ea,←h01,mul_comm a b,mul_div_cancel_right₀ _ ha.ne']
  have ed : d=G.d := by
    unfold SpatialGram.d
    rw [←ea,←h02,mul_comm a d,mul_div_cancel_right₀ _ ha.ne']
  have ec : c=G.c := by
    unfold SpatialGram.c SpatialGram.pivot1
    rw [←eb,←h11,add_sub_cancel_left,Real.sqrt_sq hc.le]
  have ee : e=G.e := by
    unfold SpatialGram.e
    rw [←eb,←ed,←ec,←h12,add_sub_cancel_left,mul_comm c e,mul_div_cancel_right₀ _ hc.ne']
  have ef : f=G.f := by
    unfold SpatialGram.f SpatialGram.pivot2
    rw [←ed,←ee,←h22]
    have hh : d^2+e^2+f^2-d^2-e^2=f^2 := by ring
    rw [hh,Real.sqrt_sq hf.le]
  exact ⟨ea,eb,ec,ed,ee,ef⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev SmoothSpatialInput (G : X→SpatialGram) (n : WithTop ℕ∞) (t : X) : Prop :=
    ContDiffAt ℝ n (fun s => (G s).g00) t ∧
    ContDiffAt ℝ n (fun s => (G s).g01) t ∧
    ContDiffAt ℝ n (fun s => (G s).g02) t ∧
    ContDiffAt ℝ n (fun s => (G s).g11) t ∧
    ContDiffAt ℝ n (fun s => (G s).g12) t ∧
    ContDiffAt ℝ n (fun s => (G s).g22) t

abbrev SmoothSpatialChart (G : X→SpatialGram) (n : WithTop ℕ∞) (t : X) : Prop :=
    ContDiffAt ℝ n (fun s => (G s).a) t ∧
    ContDiffAt ℝ n (fun s => (G s).b) t ∧
    ContDiffAt ℝ n (fun s => (G s).c) t ∧
    ContDiffAt ℝ n (fun s => (G s).d) t ∧
    ContDiffAt ℝ n (fun s => (G s).e) t ∧
    ContDiffAt ℝ n (fun s => (G s).f) t

theorem spatial_chart_smooth (G : X→SpatialGram) (n : WithTop ℕ∞) (t : X)
    (H : (G t).Strict) (D : SmoothSpatialInput G n t) : SmoothSpatialChart G n t := by
  rcases D with ⟨D00,D01,D02,D11,D12,D22⟩
  obtain ⟨ha,hc,_⟩ := (G t).pivot_roots_positive H
  have A : ContDiffAt ℝ n (fun s => (G s).a) t := D00.sqrt H.p0.ne'
  have B : ContDiffAt ℝ n (fun s => (G s).b) t := D01.div A ha.ne'
  have D' : ContDiffAt ℝ n (fun s => (G s).d) t := D02.div A ha.ne'
  have P1 : ContDiffAt ℝ n (fun s => (G s).pivot1) t := D11.sub (B.pow 2)
  have C : ContDiffAt ℝ n (fun s => (G s).c) t := P1.sqrt H.p1.ne'
  have E : ContDiffAt ℝ n (fun s => (G s).e) t := (D12.sub (B.mul D')).div C hc.ne'
  have P2 : ContDiffAt ℝ n (fun s => (G s).pivot2) t := (D22.sub (D'.pow 2)).sub (E.pow 2)
  have F : ContDiffAt ℝ n (fun s => (G s).f) t := P2.sqrt H.p2.ne'
  exact ⟨A,B,C,D',E,F⟩

/-- Parsed as ten metric entries on marked edge vectors, not normalized
area or angle input. The three spatial entries are the common facet. -/
structure LorentzGram where
  spatial : SpatialGram
  g03 : ℝ
  g13 : ℝ
  g23 : ℝ
  g33 : ℝ

def LorentzGram.u (G : LorentzGram) : ℝ := G.g03/G.spatial.a
def LorentzGram.v (G : LorentzGram) : ℝ := (G.g13-G.spatial.b*G.u)/G.spatial.c
def LorentzGram.w (G : LorentzGram) : ℝ :=
  (G.g23-G.spatial.d*G.u-G.spatial.e*G.v)/G.spatial.f
def LorentzGram.timePivot (G : LorentzGram) : ℝ := G.u^2+G.v^2+G.w^2-G.g33
def timeSign (future : Bool) : ℝ := if future then 1 else -1
def LorentzGram.time (G : LorentzGram) (future : Bool) : ℝ :=
  timeSign future*√G.timePivot

structure LorentzGram.Strict (G : LorentzGram) : Prop where
  facet : G.spatial.Strict
  timelike : 0<G.timePivot

def liftSpacelike (r : ℝ×ℝ×ℝ) : ℝ×ℝ×ℝ×ℝ := (0,r.1,r.2.1,r.2.2)
def LorentzGram.spoke0 (G : LorentzGram) : ℝ×ℝ×ℝ×ℝ := liftSpacelike G.spatial.spoke0
def LorentzGram.spoke1 (G : LorentzGram) : ℝ×ℝ×ℝ×ℝ := liftSpacelike G.spatial.spoke1
def LorentzGram.spoke2 (G : LorentzGram) : ℝ×ℝ×ℝ×ℝ := liftSpacelike G.spatial.spoke2
def LorentzGram.spoke3 (G : LorentzGram) (future : Bool) : ℝ×ℝ×ℝ×ℝ :=
  (G.time future,G.u,G.v,G.w)

def lorentzDot4 (u v : ℝ×ℝ×ℝ×ℝ) : ℝ :=
  -u.1*v.1+u.2.1*v.2.1+u.2.2.1*v.2.2.1+u.2.2.2*v.2.2.2

theorem spacelike_lift_preserves_gram (u v : ℝ×ℝ×ℝ) :
    lorentzDot4 (liftSpacelike u) (liftSpacelike v) = dot3 u v := by
  simp [lorentzDot4,liftSpacelike,dot3]

theorem LorentzGram.shared_facet_entries (G : LorentzGram) (H : G.Strict) :
    lorentzDot4 G.spoke0 G.spoke0 = G.spatial.g00 ∧
    lorentzDot4 G.spoke0 G.spoke1 = G.spatial.g01 ∧
    lorentzDot4 G.spoke0 G.spoke2 = G.spatial.g02 ∧
    lorentzDot4 G.spoke1 G.spoke1 = G.spatial.g11 ∧
    lorentzDot4 G.spoke1 G.spoke2 = G.spatial.g12 ∧
    lorentzDot4 G.spoke2 G.spoke2 = G.spatial.g22 := by
  simpa only [spoke0,spoke1,spoke2,spacelike_lift_preserves_gram] using G.spatial.exact_entries H.facet

theorem LorentzGram.exact_off_facet_entries (G : LorentzGram) (H : G.Strict) (side : Bool) :
    lorentzDot4 G.spoke0 (G.spoke3 side)=G.g03 ∧
    lorentzDot4 G.spoke1 (G.spoke3 side)=G.g13 ∧
    lorentzDot4 G.spoke2 (G.spoke3 side)=G.g23 ∧
    lorentzDot4 (G.spoke3 side) (G.spoke3 side)=G.g33 := by
  obtain ⟨ha,hc,hf⟩ := G.spatial.pivot_roots_positive H.facet
  have hu : G.spatial.a*G.u=G.g03 := mul_div_cancel₀ _ ha.ne'
  have hv : G.spatial.c*G.v=G.g13-G.spatial.b*G.u := mul_div_cancel₀ _ hc.ne'
  have hw : G.spatial.f*G.w=G.g23-G.spatial.d*G.u-G.spatial.e*G.v := mul_div_cancel₀ _ hf.ne'
  have ht : (G.time side)^2=G.timePivot := by
    have h := Real.sq_sqrt H.timelike.le
    cases side <;> simp [time,timeSign,h]
  unfold timePivot at ht
  simp only [lorentzDot4,spoke0,spoke1,spoke2,spoke3,liftSpacelike,
    SpatialGram.spoke0,SpatialGram.spoke1,SpatialGram.spoke2,zero_mul,add_zero,
    neg_zero,zero_add]
  exact ⟨hu,by linarith,by linarith,by nlinarith⟩

theorem LorentzGram.off_facet_branch_future (G : LorentzGram) (H : G.Strict) :
    0<(G.spoke3 true).1 ∧ (G.spoke3 false).1<0 := by
  change 0<G.time true ∧ G.time false<0
  have ht := Real.sqrt_pos.2 H.timelike
  simp [time,timeSign,ht]

/-- Future, not an arbitrarily sign-selected normal. It is a common
physical chosen basis normal of the marked future branch. -/
def sharedFuture : ℝ×ℝ×ℝ×ℝ := (1,0,0,0)
def IsFutureUnitFacetNormal (G : LorentzGram) (N : ℝ×ℝ×ℝ×ℝ) : Prop :=
    0<N.1 ∧ lorentzDot4 N N=-1 ∧ lorentzDot4 N G.spoke0=0 ∧
    lorentzDot4 N G.spoke1=0 ∧ lorentzDot4 N G.spoke2=0

theorem actual_future_normal_is_unit_and_orthogonal (G : LorentzGram) :
    IsFutureUnitFacetNormal G sharedFuture := by
  simp [IsFutureUnitFacetNormal,sharedFuture,lorentzDot4,LorentzGram.spoke0,LorentzGram.spoke1,LorentzGram.spoke2,liftSpacelike]

theorem LorentzGram.actual_future_normal_unique (G : LorentzGram)
    (H : G.Strict) (N : ℝ×ℝ×ℝ×ℝ) (HN : IsFutureUnitFacetNormal G N) :
    N=sharedFuture := by
  obtain ⟨ha,hc,hf⟩ := G.spatial.pivot_roots_positive H.facet
  rcases N with ⟨x, y, z, w⟩
  rcases HN with ⟨hT,hU,h0,h1,h2⟩
  change 0<x at hT
  have hy : y=0 := by
    simp only [lorentzDot4,spoke0,liftSpacelike,SpatialGram.spoke0,mul_zero,
      zero_add,add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right ha.ne'
  have hz : z=0 := by
    simp only [lorentzDot4,spoke1,liftSpacelike,SpatialGram.spoke1,hy,zero_mul,mul_zero,
      zero_add,add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right hc.ne'
  have hw : w=0 := by
    simp only [lorentzDot4,spoke2,liftSpacelike,SpatialGram.spoke2,hy,hz,zero_mul,mul_zero,
      zero_add,add_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_right hf.ne'
  have hx : x=1 := by
    simp only [lorentzDot4,hy,hz,hw,zero_mul,add_zero] at hU
    have he : (x-1)*(x+1)=0 := by nlinarith
    have hp : x+1≠0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hp)
  simp [sharedFuture,hx,hy,hz,hw]

/-- Matching the six common edge-derived Gram entries makes both marked
triangular charts agree on each facet edge. Neither fourth vertex is
identified. In this common chart the future unit normals can only match. -/
theorem matched_gram_has_common_future_frame (G H : LorentzGram)
    (Gh : G.Strict) (Hh : H.Strict) (matchGram : G.spatial=H.spatial)
    (Ng Nh : ℝ×ℝ×ℝ×ℝ) (hNg : IsFutureUnitFacetNormal G Ng)
    (hNh : IsFutureUnitFacetNormal H Nh) :
    G.spoke0=H.spoke0 ∧ G.spoke1=H.spoke1 ∧ G.spoke2=H.spoke2 ∧ Ng=Nh := by
  exact ⟨by rw [LorentzGram.spoke0,LorentzGram.spoke0,matchGram],by rw [LorentzGram.spoke1,LorentzGram.spoke1,matchGram],
    by rw [LorentzGram.spoke2,LorentzGram.spoke2,matchGram],
    (G.actual_future_normal_unique Gh Ng hNg).trans (H.actual_future_normal_unique Hh Nh hNh).symm⟩

abbrev SmoothLorentzInput (G : X→LorentzGram) (n : WithTop ℕ∞) (t : X) : Prop :=
    SmoothSpatialInput (fun s => (G s).spatial) n t ∧
    ContDiffAt ℝ n (fun s => (G s).g03) t ∧
    ContDiffAt ℝ n (fun s => (G s).g13) t ∧
    ContDiffAt ℝ n (fun s => (G s).g23) t ∧
    ContDiffAt ℝ n (fun s => (G s).g33) t

theorem lorentz_chart_smooth (G : X→LorentzGram) (n : WithTop ℕ∞) (t : X)
    (H : (G t).Strict) (D : SmoothLorentzInput G n t) (side : Bool) :
    SmoothSpatialChart (fun s => (G s).spatial) n t ∧
    ContDiffAt ℝ n (fun s => (G s).u) t ∧
    ContDiffAt ℝ n (fun s => (G s).v) t ∧
    ContDiffAt ℝ n (fun s => (G s).w) t ∧
    ContDiffAt ℝ n (fun s => (G s).time side) t := by
  rcases D with ⟨Ds,D03,D13,D23,D33⟩
  have S := spatial_chart_smooth (fun s => (G s).spatial) n t H.facet Ds
  obtain ⟨A,B,C,D',E,F⟩ := S
  obtain ⟨ha,hc,hf⟩ := (G t).spatial.pivot_roots_positive H.facet
  have U : ContDiffAt ℝ n (fun s => (G s).u) t := D03.div A ha.ne'
  have V : ContDiffAt ℝ n (fun s => (G s).v) t := (D13.sub (B.mul U)).div C hc.ne'
  have W : ContDiffAt ℝ n (fun s => (G s).w) t :=
    ((D23.sub (D'.mul U)).sub (E.mul V)).div F hf.ne'
  have P : ContDiffAt ℝ n (fun s => (G s).timePivot) t :=
    (((U.pow 2).add (V.pow 2)).add (W.pow 2)).sub D33
  have T : ContDiffAt ℝ n (fun s => (G s).time side) t :=
    contDiffAt_const.mul (P.sqrt H.timelike.ne')
  exact ⟨⟨A,B,C,D',E,F⟩,U,V,W,T⟩


def edgeEntry (sq : Fin 5 → Fin 5 → ℝ) (i j : Fin 4) : ℝ :=
  (sq 0 i.succ+sq 0 j.succ-sq i.succ j.succ)/2

def LorentzGram.fromSquaredEdges (sq : Fin 5→Fin 5→ℝ) : LorentzGram :=
  let E := edgeEntry sq
  ⟨⟨E 0 0,E 0 1,E 0 2,E 1 1,E 1 2,E 2 2⟩,E 0 3,E 1 3,E 2 3,E 3 3⟩

def LorentzGram.markedSpoke (G : LorentzGram) (side : Bool) (i : Fin 4) : ℝ×ℝ×ℝ×ℝ :=
  if i=0 then G.spoke0 else if i=1 then G.spoke1 else if i=2 then G.spoke2 else G.spoke3 side

theorem lorentz_dot4_comm (u v : ℝ×ℝ×ℝ×ℝ) : lorentzDot4 u v = lorentzDot4 v u := by
  unfold lorentzDot4
  ring

theorem edgeEntry_symmetric (sq : Fin 5→Fin 5→ℝ) (sym : ∀ i j, sq i j=sq j i)
    (i j : Fin 4) : edgeEntry sq i j=edgeEntry sq j i := by
  unfold edgeEntry
  rw [sym i.succ j.succ]
  ring

/-- Given independent squared edge data, the analytic chart reproduces
all ten entries, and hence all edges, not just the chosen facet block. -/
theorem squared_edges_realize_entire_gram (sq : Fin 5→Fin 5→ℝ) (side : Bool)
    (sym : ∀ i j, sq i j=sq j i) (H : (LorentzGram.fromSquaredEdges sq).Strict)
    (i j : Fin 4) :
    lorentzDot4 ((LorentzGram.fromSquaredEdges sq).markedSpoke side i)
      ((LorentzGram.fromSquaredEdges sq).markedSpoke side j) = edgeEntry sq i j := by
  let G := LorentzGram.fromSquaredEdges sq
  obtain ⟨h00,h01,h02,h11,h12,h22⟩ := G.shared_facet_entries H
  obtain ⟨h03,h13,h23,h33⟩ := G.exact_off_facet_entries H side
  have h10 := (lorentz_dot4_comm G.spoke1 G.spoke0).trans (h01.trans (edgeEntry_symmetric sq sym 0 1))
  have h20 := (lorentz_dot4_comm G.spoke2 G.spoke0).trans (h02.trans (edgeEntry_symmetric sq sym 0 2))
  have h21 := (lorentz_dot4_comm G.spoke2 G.spoke1).trans (h12.trans (edgeEntry_symmetric sq sym 1 2))
  have h30 := (lorentz_dot4_comm (G.spoke3 side) G.spoke0).trans (h03.trans (edgeEntry_symmetric sq sym 0 3))
  have h31 := (lorentz_dot4_comm (G.spoke3 side) G.spoke1).trans (h13.trans (edgeEntry_symmetric sq sym 1 3))
  have h32 := (lorentz_dot4_comm (G.spoke3 side) G.spoke2).trans (h23.trans (edgeEntry_symmetric sq sym 2 3))
  change lorentzDot4 (G.markedSpoke side i) (G.markedSpoke side j)=edgeEntry sq i j
  fin_cases i <;> fin_cases j <;> norm_num [LorentzGram.markedSpoke]
  · exact h00
  · exact h01
  · exact h02
  · exact h03
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h30
  · exact h31
  · exact h32
  · exact h33

def displacement (u v : ℝ×ℝ×ℝ×ℝ) : ℝ×ℝ×ℝ×ℝ :=
  (u.1-v.1,u.2.1-v.2.1,u.2.2.1-v.2.2.1,u.2.2.2-v.2.2.2)

theorem lorentz_displacement_gram (u v : ℝ×ℝ×ℝ×ℝ) :
    lorentzDot4 (displacement u v) (displacement u v) =
      lorentzDot4 u u+lorentzDot4 v v-2*lorentzDot4 u v := by
  unfold lorentzDot4 displacement
  ring

theorem squared_edges_realize_spoke_lengths (sq : Fin 5→Fin 5→ℝ) (side : Bool)
    (sym : ∀ i j, sq i j=sq j i) (diag : ∀ i, sq i i=0)
    (H : (LorentzGram.fromSquaredEdges sq).Strict) (i : Fin 4) :
    let r := (LorentzGram.fromSquaredEdges sq).markedSpoke side i
    lorentzDot4 r r = sq 0 i.succ := by
  dsimp only
  rw [squared_edges_realize_entire_gram sq side sym H]
  unfold edgeEntry
  rw [diag]
  ring

theorem squared_edges_realize_remaining_lengths (sq : Fin 5→Fin 5→ℝ) (side : Bool)
    (sym : ∀ i j, sq i j=sq j i) (diag : ∀ i, sq i i=0)
    (H : (LorentzGram.fromSquaredEdges sq).Strict) (i j : Fin 4) :
    let frame := (LorentzGram.fromSquaredEdges sq).markedSpoke side
    lorentzDot4 (displacement (frame i) (frame j)) (displacement (frame i) (frame j)) =
      sq i.succ j.succ := by
  dsimp only
  rw [lorentz_displacement_gram,squared_edges_realize_spoke_lengths sq side sym diag H,
    squared_edges_realize_spoke_lengths sq side sym diag H,
    squared_edges_realize_entire_gram sq side sym H]
  unfold edgeEntry
  ring

/-- Registration by the six common lengths forces matricial facet match.
The proof never compares the fourth, distinct neighboring vertex. -/
theorem six_common_lengths_match_facet_gram (sq s' : Fin 5→Fin 5→ℝ)
    (share : ∀ i j : Fin 4, sq i.castSucc j.castSucc=s' i.castSucc j.castSucc) :
    (LorentzGram.fromSquaredEdges sq).spatial=(LorentzGram.fromSquaredEdges s').spatial := by
  unfold LorentzGram.fromSquaredEdges
  dsimp only
  congr 1 <;> unfold edgeEntry <;>
    simp only [show (0:Fin 5)=Fin.castSucc (0:Fin 4) by decide,
      show Fin.succ (0:Fin 4)=Fin.castSucc (1:Fin 4) by decide,
      show Fin.succ (1:Fin 4)=Fin.castSucc (2:Fin 4) by decide,
      show Fin.succ (2:Fin 4)=Fin.castSucc (3:Fin 4) by decide,share]


theorem edge_entry_smooth (n : WithTop ℕ∞) (i j : Fin 4) :
    ContDiff ℝ n (fun sq : Fin 5→Fin 5→ℝ => edgeEntry sq i j) := by
  have ff (i' j' : Fin 5) : ContDiff ℝ n (fun sq : Fin 5→Fin 5→ℝ => sq i' j') :=
    contDiff_apply_apply ℝ i' j'
  exact (((ff 0 i.succ).add (ff 0 j.succ)).sub (ff i.succ j.succ)).div_const 2

theorem smooth_input_from_actual_squared_edges (sq : Fin 5→Fin 5→ℝ) (n : WithTop ℕ∞) :
    SmoothLorentzInput LorentzGram.fromSquaredEdges n sq := by
  have D (i j : Fin 4) := (edge_entry_smooth n i j).contDiffAt (x:=sq)
  exact ⟨⟨D 0 0,D 0 1,D 0 2,D 1 1,D 1 2,D 2 2⟩,D 0 3,D 1 3,D 2 3,D 3 3⟩

/-- Joint smoothness in all finite squared-edge coordinates, not only a
curve along one direction. The ten independent symmetric entries may
be inserted as a linear restriction of this chart. -/
theorem actual_squared_edges_chart_jointly_smooth (sq : Fin 5→Fin 5→ℝ) (n : WithTop ℕ∞)
    (H : (LorentzGram.fromSquaredEdges sq).Strict) (side : Bool) (i : Fin 4) :
    ContDiffAt ℝ n (fun q => (LorentzGram.fromSquaredEdges q).markedSpoke side i) sq := by
  obtain ⟨⟨A,B,C,D,E,F⟩,U,V,W,T⟩ := lorentz_chart_smooth LorentzGram.fromSquaredEdges n sq H
    (smooth_input_from_actual_squared_edges sq n) side
  have h0 : ContDiffAt ℝ n (fun q => (LorentzGram.fromSquaredEdges q).spoke0) sq := by
    exact contDiffAt_const.prodMk (A.prodMk (contDiffAt_const.prodMk contDiffAt_const))
  have h1 : ContDiffAt ℝ n (fun q => (LorentzGram.fromSquaredEdges q).spoke1) sq := by
    exact contDiffAt_const.prodMk (B.prodMk (C.prodMk contDiffAt_const))
  have h2 : ContDiffAt ℝ n (fun q => (LorentzGram.fromSquaredEdges q).spoke2) sq := by
    exact contDiffAt_const.prodMk (D.prodMk (E.prodMk F))
  have h3 : ContDiffAt ℝ n (fun q => (LorentzGram.fromSquaredEdges q).spoke3 side) sq :=
    T.prodMk (U.prodMk (V.prodMk W))
  fin_cases i <;> norm_num [LorentzGram.markedSpoke] <;>
    first | exact h0 | exact h1 | exact h2 | exact h3

theorem six_common_lengths_match_actual_future_normals (sq s' : Fin 5→Fin 5→ℝ)
    (share : ∀ i j : Fin 4, sq i.castSucc j.castSucc=s' i.castSucc j.castSucc)
    (Gm : (LorentzGram.fromSquaredEdges sq).Strict)
    (Hm : (LorentzGram.fromSquaredEdges s').Strict)
    (Ng Nh : ℝ×ℝ×ℝ×ℝ)
    (hNg : IsFutureUnitFacetNormal (.fromSquaredEdges sq) Ng)
    (hNh : IsFutureUnitFacetNormal (.fromSquaredEdges s') Nh) :
    (LorentzGram.fromSquaredEdges sq).spoke0 = (LorentzGram.fromSquaredEdges s').spoke0 ∧
    (LorentzGram.fromSquaredEdges sq).spoke1 = (LorentzGram.fromSquaredEdges s').spoke1 ∧
    (LorentzGram.fromSquaredEdges sq).spoke2 = (LorentzGram.fromSquaredEdges s').spoke2 ∧ Ng=Nh :=
  matched_gram_has_common_future_frame _ _ Gm Hm (six_common_lengths_match_facet_gram sq s' share)
    Ng Nh hNg hNh


abbrev EdgeSlot := {p : Fin 5×Fin 5 // p.1<p.2}
abbrev IndependentSquares := EdgeSlot → ℝ

theorem ten_independent_edge_slots : Fintype.card EdgeSlot=10 := by decide

def independentSquaredEdges (a : IndependentSquares) (i j : Fin 5) : ℝ :=
  if h : i < j then a ⟨(i,j),h⟩ else if h' : j < i then a ⟨(j,i),h'⟩ else 0

theorem independent_squared_edges_symmetric (a : IndependentSquares) (i j : Fin 5) :
    independentSquaredEdges a i j=independentSquaredEdges a j i := by
  rcases lt_trichotomy i j with h | h | h
  · simp [independentSquaredEdges,h,not_lt_of_gt h]
  · rw [h]
  · simp [independentSquaredEdges,h,not_lt_of_gt h]

theorem independent_squared_edges_zero_diagonal (a : IndependentSquares) (i : Fin 5) :
    independentSquaredEdges a i i=0 := by simp [independentSquaredEdges]

theorem independent_squared_edges_keeps_each_slot (a : IndependentSquares) (p : EdgeSlot) :
    independentSquaredEdges a p.val.1 p.val.2 = a p := by
  rcases p with ⟨⟨i,j⟩,h⟩
  simp [independentSquaredEdges,h]

theorem independent_squared_edges_smooth (n : WithTop ℕ∞) :
    ContDiff ℝ n independentSquaredEdges := by
  apply contDiff_pi'
  intro i
  apply contDiff_pi'
  intro j
  by_cases hi : i < j
  · simp only [independentSquaredEdges,dite_eq_left hi]
    exact contDiff_apply ℝ (fun _ : EdgeSlot => ℝ) ⟨(i,j),hi⟩
  · by_cases hj : j < i
    · simp only [independentSquaredEdges,dite_eq_right hi,dite_eq_left hj]
      exact contDiff_apply ℝ (fun _ : EdgeSlot => ℝ) ⟨(j,i),hj⟩
    · simp only [independentSquaredEdges,dite_eq_right hi,dite_eq_right hj]
      exact contDiff_const

theorem actual_ten_independent_lengths_smooth (a : IndependentSquares) (n : WithTop ℕ∞)
    (H : (LorentzGram.fromSquaredEdges (independentSquaredEdges a)).Strict)
    (side : Bool) (i : Fin 4) :
    ContDiffAt ℝ n (fun q => (LorentzGram.fromSquaredEdges (independentSquaredEdges q)).markedSpoke side i) a :=
  (actual_squared_edges_chart_jointly_smooth (independentSquaredEdges a) n H side i).comp a
    (independent_squared_edges_smooth n).contDiffAt

#print axioms actual_ten_independent_lengths_smooth

#print axioms actual_squared_edges_chart_jointly_smooth
#print axioms six_common_lengths_match_actual_future_normals

#print axioms squared_edges_realize_remaining_lengths
#print axioms six_common_lengths_match_facet_gram

#print axioms SpatialGram.exact_entries
#print axioms spatial_chart_smooth
#print axioms LorentzGram.exact_off_facet_entries
#print axioms matched_gram_has_common_future_frame
#print axioms lorentz_chart_smooth
end
end SAQG.Causal.FixedFacet

