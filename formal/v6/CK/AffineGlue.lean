import CK.FullCircle
import Gravity.MaterialMovingSeamSplit
/-! Original connected-box / finite-angle arguments are reused unchanged
with analytic forward and inverse state maps instead of a single linear
holonomy. This matters because the actual registered angle shifts by 2π. -/
noncomputable section
open Set Filter Metric
open scoped Topology Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialExterior
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
structure AnalyticDeckCovariance (Good : (LiftedTube→E)→LiftedTube→Prop)
    (T B : E→E) : Prop where
  analyticT : ∀ q, AnalyticAt ℝ T q
  analyticB : ∀ q, AnalyticAt ℝ B q
  ahead : ∀ f p, Good f p → Good (T ∘ f ∘ materialAngularDeckBack) (materialAngularDeck p)
  back : ∀ f p, Good f p → Good (B ∘ f ∘ materialAngularDeck) (materialAngularDeckBack p)

private def patchAhead {Good : (LiftedTube→E)→LiftedTube→Prop} {T B : E→E}
    (h : AnalyticDeckCovariance Good T B) (A : MaterialAnalyticCauchyPatch Good) :
    MaterialAnalyticCauchyPatch Good where
  r := A.r
  y := A.y+2*Real.pi
  hr := A.hr
  solve := T ∘ A.solve ∘ materialAngularDeckBack
  ana := by
    intro p hp
    have hm : materialAngularDeckBack p∈materialCauchyBox A.r A.y :=
      (box_deck ..).mp (by simpa only [back_deck] using hp)
    exact (h.analyticT _).comp ((A.ana _ hm).comp (analytic_deck_back p))
  good := by
    intro p hp
    have hm : materialAngularDeckBack p∈materialCauchyBox A.r A.y :=
      (box_deck ..).mp (by simpa only [back_deck] using hp)
    simpa only [back_deck] using h.ahead A.solve _ (A.good _ hm)

private def patchBack {Good : (LiftedTube→E)→LiftedTube→Prop} {T B : E→E}
    (h : AnalyticDeckCovariance Good T B) (A : MaterialAnalyticCauchyPatch Good) :
    MaterialAnalyticCauchyPatch Good where
  r := A.r
  y := A.y-2*Real.pi
  hr := A.hr
  solve := B ∘ A.solve ∘ materialAngularDeck
  ana := by
    intro p hp
    have hm : materialAngularDeck p∈materialCauchyBox A.r A.y :=
      (box_deck_back ..).mp (by simpa only [deck_back] using hp)
    exact (h.analyticB _).comp ((A.ana _ hm).comp (analytic_deck p))
  good := by
    intro p hp
    have hm : materialAngularDeck p∈materialCauchyBox A.r A.y :=
      (box_deck_back ..).mp (by simpa only [deck_back] using hp)
    simpa only [deck_back] using h.back A.solve _ (A.good _ hm)

theorem analytic_CK_union_true_deck
    {Good : (LiftedTube→E)→LiftedTube→Prop} {T B : E→E}
    (h : AnalyticDeckCovariance Good T B) (p : LiftedTube) :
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
theorem analytic_CK_glue_true_deck
    {Good : (LiftedTube→E)→LiftedTube→Prop} {T B : E→E}
    (hU : MaterialGermUnique Good) (h : AnalyticDeckCovariance Good T B)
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
theorem analytic_CK_uniform_full_circle
    {Good : (LiftedTube→E)→LiftedTube→Prop} {T B : E→E}
    (h : AnalyticDeckCovariance Good T B)
    (hExists : ∀ y : ℝ, ∃ A : MaterialAnalyticCauchyPatch Good, A.y=y) :
    ∃ r : ℝ, 0<r ∧ ball (0:Lateral) r×ˢ(univ:Set ℝ) ⊆ materialCauchyUnion Good := by
  have hO : IsOpen (materialCauchyUnion Good) := isOpen_iUnion fun A=>isOpen_ball.prod isOpen_ball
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
    fun y=>propext (analytic_CK_union_true_deck h (p.1,y))
  have hs := hper.zsmul (toIcoDiv hperiod 0 p.2) u
  rw [toIcoMod_add_toIcoDiv_zsmul hperiod 0 p.2] at hs
  exact Eq.mpr hs huu

#print axioms analytic_CK_union_true_deck
#print axioms analytic_CK_glue_true_deck
#print axioms analytic_CK_uniform_full_circle
end SAQG.Sections.Gravity.MaterialExterior
