import CK.FirstOrderBridge
import Gravity.MaterialCKAngularGlue
/-! Exact second-order CK predicate for the registered angular tube.
The checked analytic uniqueness and germ-locality are no longer inputs.
Local analytic existence and deck covariance are separate obligations. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.Sections.Gravity.MaterialCKFirstOrder SAQG.AnalyticCK
open Set Filter
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
variable {P E I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype I]
def nativeCKGood (chart : LiftedTube≃L[ℝ]TX P) (u : I→P) (F : CKLowerRhs P E I)
    (X₀ V₀ : P→E) (f : LiftedTube→E) (p : LiftedTube) : Prop :=
  let X:=f ∘ chart.symm
  let q:=chart p
  CKSecondOrderAt u F X q ∧
  AnalyticAt ℝ (flatRhs F) (readArgs u (state (physExt u X) q)) ∧
    (q.1=0 → X q=X₀ q.2 ∧ readPartial X evolutionAxis q=V₀ q.2)

theorem native_CK_glue_unique (chart : LiftedTube≃L[ℝ]TX P)
    (Hchart : ∀ y : ℝ,(chart (0,y)).1=0) (u : I→P) (F : CKLowerRhs P E I)
    (X₀ V₀ : P→E) :
    MaterialGermUnique (nativeCKGood chart u F X₀ V₀) := by
  intro y f g hf hg H
  let x:=(chart (0,y)).2
  have loc : chart (0,y)=((0:ℝ),x):=Prod.ext (Hchart y) rfl
  have inv : chart.symm (0,x)=(0,y) := by rw [←loc,chart.symm_apply_apply]
  let X:=f ∘ chart.symm
  let Y:=g ∘ chart.symm
  have A : AnalyticAt ℝ X (0,x) :=
    AnalyticAt.comp (f:=⇑chart.symm) (g:=f) (x:=((0:ℝ),x)) (inv.symm ▸ hf) (chart.symm.analyticAt _)
  have B : AnalyticAt ℝ Y (0,x) :=
    AnalyticAt.comp (f:=⇑chart.symm) (g:=g) (x:=((0:ℝ),x)) (inv.symm ▸ hg) (chart.symm.analyticAt _)
  have Q : ∀ᶠ q in 𝓝 ((0:ℝ),x),nativeCKGood chart u F X₀ V₀ f (chart.symm q) ∧
      nativeCKGood chart u F X₀ V₀ g (chart.symm q) :=
    (inv ▸ chart.symm.continuous.continuousAt.tendsto).eventually H
  have Z : ∀ᶠ q in 𝓝 ((0:ℝ),x),CKSecondOrderAt u F X q ∧ CKSecondOrderAt u F Y q := by
    refine Q.mono ?_
    intro q h;simpa only [nativeCKGood,chart.apply_symm_apply] using And.intro h.1.1 h.2.1
  have C : AnalyticAt ℝ (flatRhs F) (readArgs u (state (physExt u X) (0,x))) := by
    have J := Q.self_of_nhds
    simpa only [nativeCKGood,chart.apply_symm_apply] using J.1.2.1
  let i : P→L[ℝ]TX P:=ContinuousLinearMap.inr ℝ ℝ P
  have Q' : ∀ᶠ q : P in 𝓝 x,nativeCKGood chart u F X₀ V₀ f (chart.symm (0,q)) ∧
      nativeCKGood chart u F X₀ V₀ g (chart.symm (0,q)) := i.continuous.continuousAt.tendsto.eventually Q
  have H' : ∀ᶠ q : P in 𝓝 x,X (0,q)=Y (0,q) ∧ readPartial X evolutionAxis (0,q)=readPartial Y evolutionAxis (0,q) := by
    refine Q'.mono ?_
    intro q h
    have J (f : LiftedTube→E) (h : nativeCKGood chart u F X₀ V₀ f (chart.symm (0,q))) :
        (f ∘ chart.symm) (0,q)=X₀ q ∧ readPartial (f ∘ chart.symm) evolutionAxis (0,q)=V₀ q := by
      unfold nativeCKGood at h
      simp only [chart.apply_symm_apply] at h
      exact h.2.2 True.intro
    exact ⟨(J f h.1).1.trans (J g h.2).1.symm,(J f h.1).2.trans (J g h.2).2.symm⟩
  have E := original_second_order_CK_unique u F A B C Z (H'.mono fun _ h=>h.1) (H'.mono fun _ h=>h.2)
  have T : Tendsto chart (𝓝 (0,y)) (𝓝 ((0:ℝ),x)) := loc ▸ chart.continuous.continuousAt.tendsto
  filter_upwards [T.eventually E] with q h
  change X (chart q)=Y (chart q) at h
  simpa [X,Y,Function.comp_def] using h

private theorem germ_partial {X Y : TX P→E} {q : TX P} (H : X =ᶠ[𝓝 q] Y) (d : TX P) :
    readPartial X d =ᶠ[𝓝 q] readPartial Y d :=
  H.fderiv.mono fun _ h=>congrArg (fun T : TX P→L[ℝ]E=>T d) h

theorem native_CK_glue_local (chart : LiftedTube≃L[ℝ]TX P)
    (u : I→P) (F : CKLowerRhs P E I) (X₀ V₀ : P→E) :
    MaterialGoodGermLocal (nativeCKGood chart u F X₀ V₀) := by
  intro f g p H M
  let X:=f ∘ chart.symm
  let Y:=g ∘ chart.symm
  let q:=chart p
  have T : Tendsto chart.symm (𝓝 q) (𝓝 (chart.symm q)) := chart.symm.continuous.continuousAt.tendsto
  have R : chart.symm q=p := chart.symm_apply_apply p
  rw [R] at T
  have H' : ∀ᶠ z : LiftedTube in 𝓝 p, f z=g z := H
  have J : X=ᶠ[𝓝 q]Y := T.eventually H'
  have K : physExt u X=ᶠ[𝓝 q]physExt u Y := by
    have allW : ∀ᶠ z in 𝓝 q,∀ i,readPartial X (transverseAxis (u i)) z=readPartial Y (transverseAxis (u i)) z :=
      Filter.eventually_all.mpr (fun i=>germ_partial J (transverseAxis (u i)))
    filter_upwards [J,germ_partial J evolutionAxis,allW] with z a b c
    exact Prod.ext a (Prod.ext b (funext c))
  have Q : state (physExt u X) q=state (physExt u Y) q := by
    unfold state spaceDeriv;rw [K.eq_of_nhds,K.fderiv_eq]
  have A (d e : TX P) : readPartial (readPartial X d) e q=readPartial (readPartial Y d) e q :=
    (germ_partial (germ_partial J d) e).eq_of_nhds
  have B (d : TX P) : readPartial X d q=readPartial Y d q := (germ_partial J d).eq_of_nhds
  change CKSecondOrderAt u F X q ∧ _ ∧ _ at M
  change CKSecondOrderAt u F Y q ∧ _ ∧ _
  refine ⟨?_,Q ▸ M.2.1,?_⟩
  · have E:=M.1
    unfold CKSecondOrderAt at E ⊢
    simp_rw [A,B,J.eq_of_nhds] at E
    exact E
  · intro Hq
    change Y q=X₀ q.2 ∧ readPartial Y evolutionAxis q=V₀ q.2
    rw [←J.eq_of_nhds,←B]
    exact M.2.2 Hq

theorem native_CK_analytically_glued (chart : LiftedTube≃L[ℝ]TX P)
    (Hchart : ∀ y : ℝ,(chart (0,y)).1=0) (u : I→P) (F : CKLowerRhs P E I) (X₀ V₀ : P→E) :
    let G:=nativeCKGood chart u F X₀ V₀
    ∀ p∈materialCauchyUnion G, AnalyticAt ℝ (gluedCauchy G) p ∧ G (gluedCauchy G) p :=
  original_CK_analytic_glue (native_CK_glue_unique chart Hchart u F X₀ V₀)
    (native_CK_glue_local chart u F X₀ V₀)
#print axioms native_CK_glue_unique
#print axioms native_CK_glue_local
#print axioms native_CK_analytically_glued
end
end SAQG.Sections.Gravity.MaterialExterior
