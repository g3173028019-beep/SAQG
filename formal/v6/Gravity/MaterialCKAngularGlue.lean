import Gravity.MaterialExteriorBounds
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Order.ToIntervalMod

/-! §9 2724: construct a common analytic tube from locally existing
germs, using analytic identity on genuine connected box overlaps and
the actual 2π angular deck. The CK existence and uniqueness inputs are
explicit external theorem obligations; neither is an axiom. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Filter Metric
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialExterior
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def materialCauchyBox (r y : ℝ) : Set LiftedTube :=
  ball (0:Lateral) r ×ˢ ball y r

private theorem box_open (r y : ℝ) : IsOpen (materialCauchyBox r y) :=
  isOpen_ball.prod isOpen_ball

private theorem box_convex (r y : ℝ) : Convex ℝ (materialCauchyBox r y) :=
  (convex_ball (0:Lateral) r).prod (convex_ball y r)

/-- A good-at predicate includes the literal local differential equation
and the prescribed Cauchy readings on the actual initial transverse
slice, not a value extrapolated from another angular patch. -/
structure MaterialAnalyticCauchyPatch (Good : (LiftedTube→E)→LiftedTube→Prop) where
  r : ℝ
  y : ℝ
  hr : 0<r
  solve : LiftedTube→E
  ana : AnalyticOnNhd ℝ solve (materialCauchyBox r y)
  good : ∀ p∈materialCauchyBox r y, Good solve p

def MaterialGermUnique (Good : (LiftedTube→E)→LiftedTube→Prop) : Prop :=
  ∀ y f g, AnalyticAt ℝ f (0,y) → AnalyticAt ℝ g (0,y) →
    (∀ᶠ p in 𝓝 ((0:Lateral),y), Good f p ∧ Good g p) →
    f=ᶠ[𝓝 ((0:Lateral),y)]g

def MaterialGoodGermLocal (Good : (LiftedTube→E)→LiftedTube→Prop) : Prop :=
  ∀ f g p, f=ᶠ[𝓝 p]g → Good f p → Good g p

/-- Analytic-germ uniqueness forces equality on a whole genuine overlap.
One dials the lateral argument to zero without changing its angle; both
boxes contain the resulting base-circle point. -/
theorem original_CK_box_overlap
    {Good : (LiftedTube→E)→LiftedTube→Prop} (hU : MaterialGermUnique Good)
    (A B : MaterialAnalyticCauchyPatch Good) :
    EqOn A.solve B.solve (materialCauchyBox A.r A.y∩materialCauchyBox B.r B.y) := by
  let C := materialCauchyBox A.r A.y∩materialCauchyBox B.r B.y
  intro p hp
  have h0 : (0,p.2)∈C :=
    ⟨⟨mem_ball_self A.hr,hp.1.2⟩,⟨mem_ball_self B.hr,hp.2.2⟩⟩
  have hc : IsOpen C := (box_open ..).inter (box_open ..)
  have hcg : ∀ᶠ q in 𝓝 ((0:Lateral),p.2), Good A.solve q ∧ Good B.solve q := by
    filter_upwards [hc.mem_nhds h0] with q hq
    exact ⟨A.good q hq.1,B.good q hq.2⟩
  exact (A.ana.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (B.ana.mono inter_subset_right) ((box_convex ..).inter (box_convex ..)).isPreconnected h0
    (hU p.2 _ _ (A.ana _ h0.1) (B.ana _ h0.2) hcg) hp

def materialCauchyUnion (Good : (LiftedTube→E)→LiftedTube→Prop) : Set LiftedTube :=
  ⋃ A : MaterialAnalyticCauchyPatch Good, materialCauchyBox A.r A.y

def gluedCauchy (Good : (LiftedTube→E)→LiftedTube→Prop) (p : LiftedTube) : E := by
  classical
  exact if h : ∃ A : MaterialAnalyticCauchyPatch Good, p∈materialCauchyBox A.r A.y
    then h.choose.solve p else 0

theorem original_CK_glue_agrees
    {Good : (LiftedTube→E)→LiftedTube→Prop} (hU : MaterialGermUnique Good)
    (A : MaterialAnalyticCauchyPatch Good) {p : LiftedTube} (hp : p∈materialCauchyBox A.r A.y) :
    gluedCauchy Good p=A.solve p := by
  have hh : ∃ B : MaterialAnalyticCauchyPatch Good, p∈materialCauchyBox B.r B.y := ⟨A,hp⟩
  rw [gluedCauchy,dite_eq_left hh]
  exact original_CK_box_overlap hU hh.choose A ⟨hh.choose_spec,hp⟩

theorem original_CK_analytic_glue
    {Good : (LiftedTube→E)→LiftedTube→Prop}
    (hU : MaterialGermUnique Good) (hG : MaterialGoodGermLocal Good) :
    ∀ p∈materialCauchyUnion Good,
      AnalyticAt ℝ (gluedCauchy Good) p ∧ Good (gluedCauchy Good) p := by
  intro p hp
  obtain ⟨A,hA⟩ := mem_iUnion.mp hp
  have he : gluedCauchy Good =ᶠ[𝓝 p] A.solve := by
    filter_upwards [(box_open ..).mem_nhds hA] with q hq
    exact original_CK_glue_agrees hU A hq
  exact ⟨(A.ana p hA).congr he.symm, hG _ _ p he.symm (A.good p hA)⟩

def materialAngularDeckBack (p : LiftedTube) : LiftedTube := (p.1,p.2-2*Real.pi)

private theorem deck_back (p : LiftedTube) :
    materialAngularDeckBack (materialAngularDeck p)=p := by
  rcases p with ⟨a,y⟩
  simp [materialAngularDeckBack,materialAngularDeck]

private theorem back_deck (p : LiftedTube) :
    materialAngularDeck (materialAngularDeckBack p)=p := by
  rcases p with ⟨a,y⟩
  simp [materialAngularDeckBack,materialAngularDeck]

private theorem analytic_deck (p : LiftedTube) : AnalyticAt ℝ materialAngularDeck p := by
  exact ((ContinuousLinearMap.fst ℝ Lateral ℝ).analyticAt p).prod
    (((ContinuousLinearMap.snd ℝ Lateral ℝ).analyticAt p).add analyticAt_const)

private theorem analytic_deck_back (p : LiftedTube) : AnalyticAt ℝ materialAngularDeckBack p := by
  exact ((ContinuousLinearMap.fst ℝ Lateral ℝ).analyticAt p).prod
    (((ContinuousLinearMap.snd ℝ Lateral ℝ).analyticAt p).sub analyticAt_const)

private theorem box_deck (r y : ℝ) (p : LiftedTube) :
    materialAngularDeck p∈materialCauchyBox r (y+2*Real.pi) ↔ p∈materialCauchyBox r y := by
  simp [materialAngularDeck, materialCauchyBox, Metric.mem_ball, Real.dist_eq]

private theorem box_deck_back (r y : ℝ) (p : LiftedTube) :
    materialAngularDeckBack p∈materialCauchyBox r (y-2*Real.pi) ↔ p∈materialCauchyBox r y := by
  simp [materialAngularDeckBack,materialCauchyBox,Metric.mem_ball,Real.dist_eq]

/-- The seam contract on the actual reduced equation and data. It is
about transporting a local solution predicate, not assuming the
conclusion that solutions on the two sides already coincide. -/
structure MaterialCauchyDeckCovariance (Good : (LiftedTube→E)→LiftedTube→Prop)
    (T : E→L[ℝ]E) : Prop where
  ahead : ∀ f p, Good f p → Good (T ∘ f ∘ materialAngularDeckBack) (materialAngularDeck p)
  back : ∀ f p, Good f p → Good (T ∘ f ∘ materialAngularDeck) (materialAngularDeckBack p)

private def patchAhead {Good : (LiftedTube→E)→LiftedTube→Prop} {T : E→L[ℝ]E}
    (h : MaterialCauchyDeckCovariance Good T) (A : MaterialAnalyticCauchyPatch Good) :
    MaterialAnalyticCauchyPatch Good where
  r := A.r
  y := A.y+2*Real.pi
  hr := A.hr
  solve := T ∘ A.solve ∘ materialAngularDeckBack
  ana := by
    intro p hp
    have hm : materialAngularDeckBack p∈materialCauchyBox A.r A.y :=
      (box_deck ..).mp (by simpa only [back_deck] using hp)
    exact (T.analyticAt _).comp ((A.ana _ hm).comp (analytic_deck_back p))
  good := by
    intro p hp
    have hm : materialAngularDeckBack p∈materialCauchyBox A.r A.y :=
      (box_deck ..).mp (by simpa only [back_deck] using hp)
    simpa only [back_deck] using h.ahead A.solve _ (A.good _ hm)

private def patchBack {Good : (LiftedTube→E)→LiftedTube→Prop} {T : E→L[ℝ]E}
    (h : MaterialCauchyDeckCovariance Good T) (A : MaterialAnalyticCauchyPatch Good) :
    MaterialAnalyticCauchyPatch Good where
  r := A.r
  y := A.y-2*Real.pi
  hr := A.hr
  solve := T ∘ A.solve ∘ materialAngularDeck
  ana := by
    intro p hp
    have hm : materialAngularDeck p∈materialCauchyBox A.r A.y :=
      (box_deck_back ..).mp (by simpa only [deck_back] using hp)
    exact (T.analyticAt _).comp ((A.ana _ hm).comp (analytic_deck p))
  good := by
    intro p hp
    have hm : materialAngularDeck p∈materialCauchyBox A.r A.y :=
      (box_deck_back ..).mp (by simpa only [deck_back] using hp)
    simpa only [deck_back] using h.back A.solve _ (A.good _ hm)

theorem original_CK_union_true_deck
    {Good : (LiftedTube→E)→LiftedTube→Prop} {T : E→L[ℝ]E}
    (h : MaterialCauchyDeckCovariance Good T) (p : LiftedTube) :
    materialAngularDeck p∈materialCauchyUnion Good ↔ p∈materialCauchyUnion Good := by
  constructor
  · intro hp
    obtain ⟨A,ha⟩ := mem_iUnion.mp hp
    have hb : materialAngularDeckBack (materialAngularDeck p)∈
        materialCauchyBox (patchBack h A).r (patchBack h A).y := (box_deck_back ..).mpr ha
    rw [deck_back] at hb
    exact mem_iUnion.mpr ⟨patchBack h A,hb⟩
  · intro hp
    obtain ⟨A,ha⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨patchAhead h A,(box_deck ..).mpr ha⟩

/-- The same glued solution has the exact twisted return, not just
two coincident values at a chosen angular center. -/
theorem original_CK_glue_true_deck
    {Good : (LiftedTube→E)→LiftedTube→Prop} {T : E→L[ℝ]E}
    (hU : MaterialGermUnique Good) (h : MaterialCauchyDeckCovariance Good T)
    {p : LiftedTube} (hp : p∈materialCauchyUnion Good) :
    gluedCauchy Good (materialAngularDeck p)=T (gluedCauchy Good p) := by
  obtain ⟨A,ha⟩ := mem_iUnion.mp hp
  have hb : materialAngularDeck p∈materialCauchyBox (patchAhead h A).r (patchAhead h A).y :=
    (box_deck ..).mpr ha
  rw [original_CK_glue_agrees hU (patchAhead h A) hb,original_CK_glue_agrees hU A ha]
  simp [patchAhead,deck_back]

/-- There is one uniform positive radius on the entire actual lift;
compactness is used only for one fundamental period, then exact deck
invariance covers the remaining angles. -/
theorem original_CK_uniform_full_circle
    {Good : (LiftedTube→E)→LiftedTube→Prop} {T : E→L[ℝ]E}
    (h : MaterialCauchyDeckCovariance Good T)
    (hExists : ∀ y : ℝ, ∃ A : MaterialAnalyticCauchyPatch Good, A.y=y) :
    ∃ r : ℝ, 0<r ∧ ball (0:Lateral) r×ˢ(univ:Set ℝ) ⊆ materialCauchyUnion Good := by
  have hO : IsOpen (materialCauchyUnion Good) := isOpen_iUnion fun A=>box_open A.r A.y
  have hb : ({0}:Set Lateral)×ˢinitialAngularPeriod ⊆materialCauchyUnion Good := by
    intro p hp
    obtain ⟨A,hy⟩ := hExists p.2
    have hp0 : p.1=0 := hp.1
    exact mem_iUnion.mpr ⟨A,⟨by rw [hp0]; exact mem_ball_self A.hr,by rw [←hy]; exact mem_ball_self A.hr⟩⟩
  obtain ⟨U,J,hU,_,h0,hJ,hUJ⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hO hb
  have h0U : (0:Lateral)∈U := h0 (mem_singleton 0)
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  refine ⟨r,hr,?_⟩
  intro p hp
  have hperiod : 0<2*Real.pi := by positivity
  let u := toIcoMod hperiod 0 p.2
  have hu : u∈initialAngularPeriod := Ico_subset_Icc_self (toIcoMod_mem_Ico' hperiod p.2)
  have huu : (p.1,u)∈materialCauchyUnion Good := hUJ ⟨hR hp.1,hJ hu⟩
  have hper : Function.Periodic (fun y : ℝ=>(p.1,y)∈materialCauchyUnion Good) (2*Real.pi) :=
    fun y=>propext (original_CK_union_true_deck h (p.1,y))
  have hs := hper.zsmul (toIcoDiv hperiod 0 p.2) u
  rw [toIcoMod_add_toIcoDiv_zsmul hperiod 0 p.2] at hs
  exact Eq.mpr hs huu

#print axioms original_CK_box_overlap
#print axioms original_CK_glue_agrees
#print axioms original_CK_analytic_glue
#print axioms original_CK_union_true_deck
#print axioms original_CK_glue_true_deck
#print axioms original_CK_uniform_full_circle
end SAQG.Sections.Gravity.MaterialExterior
