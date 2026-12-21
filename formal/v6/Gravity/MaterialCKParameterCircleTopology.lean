import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
/-! Generalize the already checked convex-box angular gluing to an
arbitrary real lateral space L. The physical version used L=ℝ³; this
version can use the actual lateral space times preparation parameters.
The deck translates the angle only. The registered field deck is not
replaced by a linear holonomy. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter Metric
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialExterior.ParameterCircle
variable {L E : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def box (r y : ℝ) : Set (L × ℝ) :=
  ball (0:L) r ×ˢ ball y r

omit [NormedSpace ℝ L] in
private theorem box_open (r y : ℝ) : IsOpen (box (L:=L) r y) :=
  isOpen_ball.prod isOpen_ball

private theorem box_convex (r y : ℝ) : Convex ℝ (box (L:=L) r y) :=
  (convex_ball (0:L) r).prod (convex_ball y r)

/-- A good-at predicate includes the literal local differential equation
and the prescribed Cauchy readings on the actual initial transverse
slice, not a value extrapolated from another angular patch. -/
structure Patch (Good : ((L × ℝ)→E)→(L × ℝ)→Prop) where
  r : ℝ
  y : ℝ
  hr : 0<r
  solve : (L × ℝ)→E
  ana : AnalyticOnNhd ℝ solve (box r y)
  good : ∀ p∈box r y, Good solve p

def GermUnique (Good : ((L × ℝ)→E)→(L × ℝ)→Prop) : Prop :=
  ∀ y f g, AnalyticAt ℝ f (0,y) → AnalyticAt ℝ g (0,y) →
    (∀ᶠ p in 𝓝 ((0:L),y), Good f p ∧ Good g p) →
    f=ᶠ[𝓝 ((0:L),y)]g

def GermLocal (Good : ((L × ℝ)→E)→(L × ℝ)→Prop) : Prop :=
  ∀ f g p, f=ᶠ[𝓝 p]g → Good f p → Good g p

/-- Analytic-germ uniqueness forces equality on a whole genuine overlap.
One dials the lateral argument to zero without changing its angle; both
boxes contain the resulting base-circle point. -/
theorem boxes_agree
    {Good : ((L × ℝ)→E)→(L × ℝ)→Prop} (hU : GermUnique Good)
    (A B : Patch Good) :
    EqOn A.solve B.solve (box A.r A.y∩box B.r B.y) := by
  let C : Set (L × ℝ) := box A.r A.y∩box B.r B.y
  intro p hp
  have h0 : (0,p.2)∈C :=
    ⟨⟨mem_ball_self A.hr,hp.1.2⟩,⟨mem_ball_self B.hr,hp.2.2⟩⟩
  have hc : IsOpen C := (box_open (L:=L) ..).inter (box_open ..)
  have hcg : ∀ᶠ q in 𝓝 ((0:L),p.2), Good A.solve q ∧ Good B.solve q := by
    filter_upwards [hc.mem_nhds h0] with q hq
    exact ⟨A.good q hq.1,B.good q hq.2⟩
  exact (A.ana.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (B.ana.mono inter_subset_right) ((box_convex (L:=L) ..).inter (box_convex ..)).isPreconnected h0
    (hU p.2 _ _ (A.ana _ h0.1) (B.ana _ h0.2) hcg) hp

def patchUnion (Good : ((L × ℝ)→E)→(L × ℝ)→Prop) : Set (L × ℝ) :=
  ⋃ A : Patch Good, box A.r A.y

def glued (Good : ((L × ℝ)→E)→(L × ℝ)→Prop) (p : (L × ℝ)) : E := by
  classical
  exact if h : ∃ A : Patch Good, p∈box A.r A.y
    then h.choose.solve p else 0

theorem glued_eq_patch
    {Good : ((L × ℝ)→E)→(L × ℝ)→Prop} (hU : GermUnique Good)
    (A : Patch Good) {p : (L × ℝ)} (hp : p∈box A.r A.y) :
    glued Good p=A.solve p := by
  have hh : ∃ B : Patch Good, p∈box B.r B.y := ⟨A,hp⟩
  rw [glued,dite_eq_left hh]
  exact boxes_agree hU hh.choose A ⟨hh.choose_spec,hp⟩

theorem glued_is_good
    {Good : ((L × ℝ)→E)→(L × ℝ)→Prop}
    (hU : GermUnique Good) (hG : GermLocal Good) :
    ∀ p∈patchUnion Good,
      AnalyticAt ℝ (glued Good) p ∧ Good (glued Good) p := by
  intro p hp
  obtain ⟨A,hA⟩ := mem_iUnion.mp hp
  have he : glued Good =ᶠ[𝓝 p] A.solve := by
    filter_upwards [(box_open ..).mem_nhds hA] with q hq
    exact glued_eq_patch hU A hq
  exact ⟨(A.ana p hA).congr he.symm, hG _ _ p he.symm (A.good p hA)⟩

def deckBack (p : (L × ℝ)) : (L × ℝ) := (p.1,p.2-2*Real.pi)


def deck (p : (L × ℝ)) : (L × ℝ) := (p.1,p.2+2*Real.pi)

omit [NormedAddCommGroup L] [NormedSpace ℝ L] in
private theorem deck_back (p : (L × ℝ)) :
    deckBack (deck p)=p := by
  rcases p with ⟨a,y⟩
  simp [deckBack,deck]

omit [NormedAddCommGroup L] [NormedSpace ℝ L] in
private theorem back_deck (p : (L × ℝ)) :
    deck (deckBack p)=p := by
  rcases p with ⟨a,y⟩
  simp [deckBack,deck]

private theorem analytic_deck (p : (L × ℝ)) : AnalyticAt ℝ deck p := by
  exact ((ContinuousLinearMap.fst ℝ L ℝ).analyticAt p).prod
    (((ContinuousLinearMap.snd ℝ L ℝ).analyticAt p).add analyticAt_const)

private theorem analytic_deck_back (p : (L × ℝ)) : AnalyticAt ℝ deckBack p := by
  exact ((ContinuousLinearMap.fst ℝ L ℝ).analyticAt p).prod
    (((ContinuousLinearMap.snd ℝ L ℝ).analyticAt p).sub analyticAt_const)

omit [NormedSpace ℝ L] in
private theorem box_deck (r y : ℝ) (p : (L × ℝ)) :
    deck p∈box r (y+2*Real.pi) ↔ p∈box r y := by
  simp [deck, box, Metric.mem_ball, Real.dist_eq]

omit [NormedSpace ℝ L] in
private theorem box_deck_back (r y : ℝ) (p : (L × ℝ)) :
    deckBack p∈box r (y-2*Real.pi) ↔ p∈box r y := by
  simp [deckBack,box,Metric.mem_ball,Real.dist_eq]

/-- The seam contract on the actual reduced equation and data. It is
about transporting a local solution predicate, not assuming the
conclusion that solutions on the two sides already coincide. -/
structure DeckCovariance (Good : ((L × ℝ)→E)→(L × ℝ)→Prop)
    (T B : E→E) : Prop where
  analyticT : ∀ q, AnalyticAt ℝ T q
  analyticB : ∀ q, AnalyticAt ℝ B q
  ahead : ∀ f p, Good f p → Good (T ∘ f ∘ deckBack) (deck p)
  back : ∀ f p, Good f p → Good (B ∘ f ∘ deck) (deckBack p)

private def patchAhead {Good : ((L × ℝ)→E)→(L × ℝ)→Prop} {T B : E→E}
    (h : DeckCovariance Good T B) (A : Patch Good) :
    Patch Good where
  r := A.r
  y := A.y+2*Real.pi
  hr := A.hr
  solve := T ∘ A.solve ∘ deckBack
  ana := by
    intro p hp
    have hm : deckBack p∈box A.r A.y :=
      (box_deck ..).mp (by simpa only [back_deck] using hp)
    exact (h.analyticT _).comp ((A.ana _ hm).comp (analytic_deck_back p))
  good := by
    intro p hp
    have hm : deckBack p∈box A.r A.y :=
      (box_deck ..).mp (by simpa only [back_deck] using hp)
    simpa only [back_deck] using h.ahead A.solve _ (A.good _ hm)

private def patchBack {Good : ((L × ℝ)→E)→(L × ℝ)→Prop} {T B : E→E}
    (h : DeckCovariance Good T B) (A : Patch Good) :
    Patch Good where
  r := A.r
  y := A.y-2*Real.pi
  hr := A.hr
  solve := B ∘ A.solve ∘ deck
  ana := by
    intro p hp
    have hm : deck p∈box A.r A.y :=
      (box_deck_back ..).mp (by simpa only [deck_back] using hp)
    exact (h.analyticB _).comp ((A.ana _ hm).comp (analytic_deck p))
  good := by
    intro p hp
    have hm : deck p∈box A.r A.y :=
      (box_deck_back ..).mp (by simpa only [deck_back] using hp)
    simpa only [deck_back] using h.back A.solve _ (A.good _ hm)

theorem union_true_deck
    {Good : ((L × ℝ)→E)→(L × ℝ)→Prop} {T B : E→E}
    (h : DeckCovariance Good T B) (p : (L × ℝ)) :
    deck p∈patchUnion Good ↔ p∈patchUnion Good := by
  constructor
  · intro hp
    obtain ⟨A,ha⟩ := mem_iUnion.mp hp
    have hb : deckBack (deck p)∈
        box (patchBack h A).r (patchBack h A).y := (box_deck_back ..).mpr ha
    rw [deck_back] at hb
    exact mem_iUnion.mpr ⟨patchBack h A,hb⟩
  · intro hp
    obtain ⟨A,ha⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨patchAhead h A,(box_deck ..).mpr ha⟩

/-- The same glued solution has the exact twisted return, not just
two coincident values at a chosen angular center. -/
theorem glue_true_deck
    {Good : ((L × ℝ)→E)→(L × ℝ)→Prop} {T B : E→E}
    (hU : GermUnique Good) (h : DeckCovariance Good T B)
    {p : (L × ℝ)} (hp : p∈patchUnion Good) :
    glued Good (deck p)=T (glued Good p) := by
  obtain ⟨A,ha⟩ := mem_iUnion.mp hp
  have hb : deck p∈box (patchAhead h A).r (patchAhead h A).y :=
    (box_deck ..).mpr ha
  rw [glued_eq_patch hU (patchAhead h A) hb,glued_eq_patch hU A ha]
  simp [patchAhead,deck_back]

/-- There is one uniform positive radius on the entire actual lift;
compactness is used only for one fundamental period, then exact deck
invariance covers the remaining angles. -/
theorem uniform_registered_circle
    {Good : ((L × ℝ)→E)→(L × ℝ)→Prop} {T B : E→E}
    (h : DeckCovariance Good T B)
    (hExists : ∀ y : ℝ, ∃ A : Patch Good, A.y=y) :
    ∃ r : ℝ, 0<r ∧ ball (0:L) r×ˢ(univ:Set ℝ) ⊆ patchUnion Good := by
  have hO : IsOpen (patchUnion Good) := isOpen_iUnion fun A=>isOpen_ball.prod isOpen_ball
  have hb : ({0}:Set L)×ˢ(Icc (0:ℝ) (2*Real.pi)) ⊆patchUnion Good := by
    intro p hp
    obtain ⟨A,hy⟩ := hExists p.2
    have hp0 : p.1=0 := hp.1
    exact mem_iUnion.mpr ⟨A,⟨by rw [hp0]; exact mem_ball_self A.hr,by rw [←hy]; exact mem_ball_self A.hr⟩⟩
  obtain ⟨U,J,hU,_,h0,hJ,hUJ⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hO hb
  have h0U : (0:L)∈U := h0 (mem_singleton 0)
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  refine ⟨r,hr,?_⟩
  intro p hp
  have hperiod : 0<2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  let u := toIcoMod hperiod 0 p.2
  have hu : u∈(Icc (0:ℝ) (2*Real.pi)) := Ico_subset_Icc_self (toIcoMod_mem_Ico' hperiod p.2)
  have huu : (p.1,u)∈patchUnion Good := hUJ ⟨hR hp.1,hJ hu⟩
  have hper : Function.Periodic (fun y : ℝ=>(p.1,y)∈patchUnion Good) (2*Real.pi) :=
    fun y=>propext (union_true_deck h (p.1,y))
  have hs := hper.zsmul (toIcoDiv hperiod 0 p.2) u
  rw [toIcoMod_add_toIcoDiv_zsmul hperiod 0 p.2] at hs
  exact Eq.mpr hs huu


omit [NormedSpace ℝ L] in
/-- Uniform persistence of any true open strict gate around the
fundamental angular circle. This is applied to the actual analytic
jet readouts, with the positive original margins proved separately. -/
theorem uniform_open_gate_over_fundamental_circle {V : Set (L × ℝ)}
    (o : IsOpen V) (H : ({0} : Set L) ×ˢ Icc (0:ℝ) (2*Real.pi) ⊆ V) :
    ∃ r > (0 : ℝ), ball (0:L) r ×ˢ Icc (0:ℝ) (2*Real.pi) ⊆ V := by
  obtain ⟨U,J,hU,_,h0,hJ,hUJ⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc o H
  have h0U : (0:L)∈U := h0 (mem_singleton 0)
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  exact ⟨r,hr,(prod_mono hR hJ).trans hUJ⟩

omit [NormedSpace ℝ L] in
/-- A single positive quantitative lower bound for both strict gates,
on a closed smaller physical-and-parameter tube. The inputs need
only be continuous near the reference circle, not an exterior
continuation of the selected analytic branch. -/
theorem uniform_parameter_rank_and_curl_margin
    (detReadout curlSq : L × ℝ → ℝ) {U : Set (L × ℝ)} (hU : IsOpen U)
    (base : ({0} : Set L) ×ˢ Icc (0:ℝ) (2*Real.pi) ⊆ U)
    (hD : ContinuousOn detReadout U) (hF : ContinuousOn curlSq U)
    (hD0 : ∀ y ∈ Icc (0:ℝ) (2*Real.pi), detReadout (0,y) ≠ 0)
    (hF0 : ∀ y ∈ Icc (0:ℝ) (2*Real.pi), 0 < curlSq (0,y)) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ∀ p ∈ closedBall (0:L) r ×ˢ Icc (0:ℝ) (2*Real.pi),
        p ∈ U ∧ c ≤ |detReadout p| ∧ c ≤ curlSq p := by
  let J := Icc (0:ℝ) (2*Real.pi)
  let μ (p : L × ℝ) := min |detReadout p| (curlSq p)
  have hμ : ContinuousOn μ U := hD.abs.inf hF
  let b (y : ℝ) : L × ℝ := (0,y)
  have bJ : MapsTo b J U := fun _ hy => base ⟨rfl,hy⟩
  have hb : Continuous b := continuous_const.prodMk continuous_id
  have h0 : (0:ℝ) ∈ J := ⟨le_rfl, le_of_lt (mul_pos (by norm_num) Real.pi_pos)⟩
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,h0⟩ (hμ.comp hb.continuousOn bJ)
  have hp : 0 < μ (b z) := lt_min (abs_pos.mpr (hD0 z hz)) (hF0 z hz)
  let c := μ (b z)/2
  have hc : 0 < c := half_pos hp
  let O := {p ∈ U | c < μ p}
  have hO : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    exact inter_mem (hU.mem_nhds hp.1)
      ((hμ.continuousAt (hU.mem_nhds hp.1)).tendsto.eventually (Ioi_mem_nhds hp.2))
  have hbase : ({0} : Set L) ×ˢ J ⊆ O := by
    intro p hp
    have h₀ : p.1 = 0 := hp.1
    have E : b p.2 = p := Prod.ext h₀.symm rfl
    have H : μ (b z) ≤ μ p := (hmin hp.2).trans_eq (congrArg μ E)
    exact ⟨base hp, (half_lt_self ‹0 < μ (b z)›).trans_le H⟩
  obtain ⟨r,hr,hM⟩ := uniform_open_gate_over_fundamental_circle hO hbase
  refine ⟨r/2,c,half_pos hr,hc,?_⟩
  intro p hp
  have H := hM ⟨hp.1.trans_lt (half_lt_self hr),hp.2⟩
  exact ⟨H.1,(H.2.trans_le (min_le_left _ _)).le,(H.2.trans_le (min_le_right _ _)).le⟩

#print axioms boxes_agree
#print axioms glued_is_good
#print axioms glue_true_deck
#print axioms uniform_registered_circle
#print axioms uniform_open_gate_over_fundamental_circle
#print axioms uniform_parameter_rank_and_curl_margin
end SAQG.Sections.Gravity.MaterialExterior.ParameterCircle
