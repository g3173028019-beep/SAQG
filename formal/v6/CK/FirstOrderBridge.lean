import CK.Uniqueness
import Gravity.MaterialCKFirstOrder
/-! Connect generic CK uniqueness back to the manuscript's *actual*
enlarged variables, including both families of transverse derivatives. -/
namespace SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.AnalyticCK ContinuousLinearMap Filter
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 770000
variable {P E I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype I]

abbrev Ext (E I : Type*):=E×E×(I→E)
def enlarged (X V : TX P→E) (W : I→TX P→E) (p : TX P) : Ext E I := (X p,V p,fun i=>W i p)
def physExt (u : I→P) (X : TX P→E) : TX P→Ext E I :=
  enlarged X (readPartial X evolutionAxis) (fun i=>readPartial X (transverseAxis (u i)))
abbrev CKArguments (P E I : Type*):=TX P × E × E × (I→E) × (I→I→E) × (I→E)
def flatRhs (F : CKLowerRhs P E I) (a : CKArguments P E I) : E :=
  F a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
abbrev ExtState (P E I : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] :=
  TX P×Ext E I×(P→L[ℝ]Ext E I)
def readArgs (u : I→P) (s : ExtState P E I) : CKArguments P E I :=
  (s.1,s.2.1.1,s.2.1.2.1,s.2.1.2.2,fun i j=>(s.2.2 (u i)).2.2 j,
    fun i=>(s.2.2 (u i)).2.1)
def sysRhs (u : I→P) (F : CKLowerRhs P E I) (s : ExtState P E I) : Ext E I :=
  (s.2.1.2.1,flatRhs F (readArgs u s),fun i=>(s.2.2 (u i)).2.1)

theorem enlarged_analytic {X V : TX P→E} {W : I→TX P→E} {p : TX P}
    (a : AnalyticAt ℝ X p) (b : AnalyticAt ℝ V p) (c : ∀ i,AnalyticAt ℝ (W i) p) :
    AnalyticAt ℝ (enlarged X V W) p :=
  a.prod (b.prod (AnalyticAt.pi c))

theorem physical_enlarged_analytic (u : I→P) {X : TX P→E} {p : TX P} (a : AnalyticAt ℝ X p) :
    AnalyticAt ℝ (physExt u X) p :=
  enlarged_analytic a (original_ck_partial_analytic a _) (fun _=>original_ck_partial_analytic a _)

private theorem aFst {D A B : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : D→A×B} {x : D} (h : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun x=>(f x).1) x :=
  (ContinuousLinearMap.fst ℝ A B).analyticAt _ |>.comp h
private theorem aSnd {D A B : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : D→A×B} {x : D} (h : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun x=>(f x).2) x :=
  (ContinuousLinearMap.snd ℝ A B).analyticAt _ |>.comp h

private theorem getAnalytic (d : P) (s : ExtState P E I) :
    AnalyticAt ℝ (fun z : ExtState P E I=>z.2.2 d) s :=
  ((ContinuousLinearMap.apply ℝ (Ext E I) d).analyticAt _).comp
    (aSnd (analyticAt_snd : AnalyticAt ℝ (fun z : ExtState P E I=>z.2) s))

theorem rhs_arguments_analytic (u : I→P) (s : ExtState P E I) : AnalyticAt ℝ (readArgs u) s := by
  have J (i j : I) : AnalyticAt ℝ (fun z : ExtState P E I=>(z.2.2 (u i)).2.2 j) s :=
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I=>E) j).analyticAt _).comp (aSnd (aSnd (getAnalytic (u i) s)))
  have K (i : I) := aFst (aSnd (getAnalytic (u i) s))
  have C : AnalyticAt ℝ (fun z : ExtState P E I=>z.2.1) s := aFst analyticAt_snd
  unfold readArgs
  exact analyticAt_fst.prod ((aFst C).prod ((aFst (aSnd C)).prod
    ((aSnd (aSnd C)).prod ((AnalyticAt.pi (fun i=>AnalyticAt.pi (J i))).prod (AnalyticAt.pi K)))))

theorem system_rhs_analytic (u : I→P) (F : CKLowerRhs P E I) (s : ExtState P E I)
    (H : AnalyticAt ℝ (flatRhs F) (readArgs u s)) : AnalyticAt ℝ (sysRhs u F) s := by
  have C : AnalyticAt ℝ (fun z : ExtState P E I=>z.2.1) s := aFst analyticAt_snd
  unfold sysRhs
  exact (aFst (aSnd C)).prod ((H.comp (rhs_arguments_analytic u s)).prod
    (AnalyticAt.pi (fun i=>aFst (aSnd (getAnalytic (u i) s)))))

private theorem read_enlarged (d : TX P) {X V : TX P→E} {W : I→TX P→E} {p : TX P}
    (U : AnalyticAt ℝ X p) (V₀ : AnalyticAt ℝ V p) (W₀ : ∀ i,AnalyticAt ℝ (W i) p) :
    fderiv ℝ (enlarged X V W) p d = (readPartial X d p,readPartial V d p,fun i=>readPartial (W i) d p) := by
  unfold enlarged
  have Wd : DifferentiableAt ℝ (fun q=>fun i=>W i q) p := (AnalyticAt.pi W₀).differentiableAt
  have Df : DifferentiableAt ℝ X p:=U.differentiableAt
  have Dg : DifferentiableAt ℝ V p:=V₀.differentiableAt
  rw [(Df.hasFDerivAt.prodMk (Dg.hasFDerivAt.prodMk Wd.hasFDerivAt)).fderiv]
  change (readPartial X d p,readPartial V d p,fderiv ℝ (fun q=>fun i=>W i q) p d) = _
  congr 2
  funext i
  have J := ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I=>E) i).hasFDerivAt.comp p Wd.hasFDerivAt).fderiv
  exact (congrArg (fun L : TX P→L[ℝ]E=>L d) J).symm

theorem enlarged_satisfies_original_iff (u : I→P) (F : CKLowerRhs P E I)
    {X V : TX P→E} {W : I→TX P→E} {p : TX P}
    (X₀ : AnalyticAt ℝ X p) (V₀ : AnalyticAt ℝ V p) (W₀ : ∀ i,AnalyticAt ℝ (W i) p) :
    timeDeriv (enlarged X V W) p=sysRhs u F (state (enlarged X V W) p) ↔ CKFirstOrderAt u F X V W p := by
  have S (a : P) : spaceDeriv (enlarged X V W) p a =
      (readPartial X (0,a) p,readPartial V (0,a) p,fun i=>readPartial (W i) (0,a) p) :=
    read_enlarged (0,a) X₀ V₀ W₀
  unfold timeDeriv
  rw [read_enlarged _ X₀ V₀ W₀]
  unfold sysRhs readArgs flatRhs state
  dsimp only
  simp_rw [S]
  change (readPartial X evolutionAxis p,readPartial V evolutionAxis p,fun i=>readPartial (W i) evolutionAxis p)=
    (V p,F p (X p) (V p) (fun i=>W i p)
      (fun i j=>readPartial (W j) (transverseAxis (u i)) p) (fun i=>readPartial V (transverseAxis (u i)) p),
      fun i=>readPartial V (transverseAxis (u i)) p) ↔ _
  simp only [Prod.mk.injEq,funext_iff,CKFirstOrderAt]
  tauto

private theorem read_partial_space_of_equal {X Y : TX P→E} {x : P} (w : P)
    (U : AnalyticAt ℝ X (0,x)) (V : AnalyticAt ℝ Y (0,x))
    (D : (fun y=>X (0,y)) =ᶠ[𝓝 x] (fun y=>Y (0,y))) :
    readPartial X (transverseAxis w) (0,x)=readPartial Y (transverseAxis w) (0,x) := by
  have g := D.fderiv_eq (𝕜:=ℝ)
  let i : P→L[ℝ]TX P:=ContinuousLinearMap.inr ℝ ℝ P
  have C := (U.differentiableAt.hasFDerivAt.comp x i.hasFDerivAt).fderiv
  have B := (V.differentiableAt.hasFDerivAt.comp x i.hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>X (0,y)) x= _ at C
  change fderiv ℝ (fun y=>Y (0,y)) x= _ at B
  rw [C,B] at g
  exact congrArg (fun L : P→L[ℝ] E=>L w) g

theorem original_second_order_CK_unique (u : I→P) (F : CKLowerRhs P E I)
    {X Y : TX P→E} {x : P} (U : AnalyticAt ℝ X (0,x)) (V : AnalyticAt ℝ Y (0,x))
    (F₀ : AnalyticAt ℝ (flatRhs F) (readArgs u (state (physExt u X) (0,x))))
    (S : ∀ᶠ q in 𝓝 ((0:ℝ),x),CKSecondOrderAt u F X q ∧ CKSecondOrderAt u F Y q)
    (D : (fun y=>X (0,y)) =ᶠ[𝓝 x] (fun y=>Y (0,y)))
    (N : (fun y=>readPartial X evolutionAxis (0,y)) =ᶠ[𝓝 x] (fun y=>readPartial Y evolutionAxis (0,y))) :
    X=ᶠ[𝓝 ((0:ℝ),x)]Y := by
  have C : (fun y=>physExt u X (0,y)) =ᶠ[𝓝 x] (fun y=>physExt u Y (0,y)) := by
    filter_upwards [D.eventually_nhds,D,N,(ContinuousLinearMap.inr ℝ ℝ P).continuous.continuousAt.tendsto.eventually U.eventually_analyticAt,
      (ContinuousLinearMap.inr ℝ ℝ P).continuous.continuousAt.tendsto.eventually V.eventually_analyticAt] with y d s v au av
    exact Prod.ext s (Prod.ext v (funext (fun i=>read_partial_space_of_equal (u i) au av d)))
  have J : ∀ᶠ q in 𝓝 ((0:ℝ),x), timeDeriv (physExt u X) q=sysRhs u F (state (physExt u X) q) ∧
      timeDeriv (physExt u Y) q=sysRhs u F (state (physExt u Y) q) := by
    filter_upwards [S,U.eventually_analyticAt,V.eventually_analyticAt] with q h a b
    exact ⟨(enlarged_satisfies_original_iff u F a (original_ck_partial_analytic a _) (fun _=>original_ck_partial_analytic a _)).mpr
      (original_ck_second_to_first u F a h.1),(enlarged_satisfies_original_iff u F b
      (original_ck_partial_analytic b _) (fun _=>original_ck_partial_analytic b _)).mpr (original_ck_second_to_first u F b h.2)⟩
  have Q:=analytic_ck_unique_germ (sysRhs u F) (physExt u X) (physExt u Y) (physical_enlarged_analytic u U)
    (physical_enlarged_analytic u V) (system_rhs_analytic u F _ F₀) (J.mono fun _ h=>h.1) (J.mono fun _ h=>h.2) C
  exact Q.mono fun _ h=>congrArg Prod.fst h
#print axioms rhs_arguments_analytic
#print axioms system_rhs_analytic
#print axioms enlarged_satisfies_original_iff
#print axioms original_second_order_CK_unique
end
end SAQG.Sections.Gravity.MaterialCKFirstOrder
