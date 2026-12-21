import Gravity.MaterialCKPassiveParameters
import Gravity.MaterialCKParameterCircleTopology
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
/-! Genuine analytic patches via the parameter-extended nonlinear CK
equation; the positive radius is obtained from one fundamental circle. -/
namespace SAQG.Sections.Gravity.MaterialExterior.ParameterCircle
open SAQG.Sections.Gravity.MaterialCKFirstOrder SAQG.AnalyticCK ContinuousLinearMap
open Set Filter Metric
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
variable {L P E I : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype I]

def JointGood (chart : (L × ℝ)≃L[ℝ]TX P) (u : I→P) (F : CKLowerRhs P E I)
    (X₀ V₀ : P→E) (f : (L × ℝ)→E) (p : (L × ℝ)) : Prop :=
  let X:=f ∘ chart.symm
  let q:=chart p
  CKSecondOrderAt u F X q ∧
  AnalyticAt ℝ (flatRhs F) (readArgs u (state (physExt u X) q)) ∧
    (q.1=0 → X q=X₀ q.2 ∧ readPartial X evolutionAxis q=V₀ q.2)

theorem joint_glue_unique (chart : (L × ℝ)≃L[ℝ]TX P)
    (Hchart : ∀ y : ℝ,(chart (0,y)).1=0) (u : I→P) (F : CKLowerRhs P E I)
    (X₀ V₀ : P→E) :
    GermUnique (JointGood chart u F X₀ V₀) := by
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
  have Q : ∀ᶠ q in 𝓝 ((0:ℝ),x),JointGood chart u F X₀ V₀ f (chart.symm q) ∧
      JointGood chart u F X₀ V₀ g (chart.symm q) :=
    (inv ▸ chart.symm.continuous.continuousAt.tendsto).eventually H
  have Z : ∀ᶠ q in 𝓝 ((0:ℝ),x),CKSecondOrderAt u F X q ∧ CKSecondOrderAt u F Y q := by
    refine Q.mono ?_
    intro q h;simpa only [JointGood,chart.apply_symm_apply] using And.intro h.1.1 h.2.1
  have C : AnalyticAt ℝ (flatRhs F) (readArgs u (state (physExt u X) (0,x))) := by
    have J := Q.self_of_nhds
    simpa only [JointGood,chart.apply_symm_apply] using J.1.2.1
  let i : P→L[ℝ]TX P:=ContinuousLinearMap.inr ℝ ℝ P
  have Q' : ∀ᶠ q : P in 𝓝 x,JointGood chart u F X₀ V₀ f (chart.symm (0,q)) ∧
      JointGood chart u F X₀ V₀ g (chart.symm (0,q)) := i.continuous.continuousAt.tendsto.eventually Q
  have H' : ∀ᶠ q : P in 𝓝 x,X (0,q)=Y (0,q) ∧ readPartial X evolutionAxis (0,q)=readPartial Y evolutionAxis (0,q) := by
    refine Q'.mono ?_
    intro q h
    have J (f : (L × ℝ)→E) (h : JointGood chart u F X₀ V₀ f (chart.symm (0,q))) :
        (f ∘ chart.symm) (0,q)=X₀ q ∧ readPartial (f ∘ chart.symm) evolutionAxis (0,q)=V₀ q := by
      unfold JointGood at h
      simp only [chart.apply_symm_apply] at h
      exact h.2.2 True.intro
    exact ⟨(J f h.1).1.trans (J g h.2).1.symm,(J f h.1).2.trans (J g h.2).2.symm⟩
  have E := original_second_order_CK_unique u F A B C Z (H'.mono fun _ h=>h.1) (H'.mono fun _ h=>h.2)
  have T : Tendsto chart (𝓝 (0,y)) (𝓝 ((0:ℝ),x)) := loc ▸ chart.continuous.continuousAt.tendsto
  filter_upwards [T.eventually E] with q h
  change X (chart q)=Y (chart q) at h
  simpa [X,Y,Function.comp_def] using h

omit [CompleteSpace P] [CompleteSpace E] in
private theorem germ_partial {X Y : TX P→E} {q : TX P} (H : X =ᶠ[𝓝 q] Y) (d : TX P) :
    readPartial X d =ᶠ[𝓝 q] readPartial Y d :=
  H.fderiv.mono fun _ h=>congrArg (fun T : TX P→L[ℝ]E=>T d) h

omit [CompleteSpace P] [CompleteSpace E] in
theorem joint_glue_local (chart : (L × ℝ)≃L[ℝ]TX P)
    (u : I→P) (F : CKLowerRhs P E I) (X₀ V₀ : P→E) :
    GermLocal (JointGood chart u F X₀ V₀) := by
  intro f g p H M
  let X:=f ∘ chart.symm
  let Y:=g ∘ chart.symm
  let q:=chart p
  have T : Tendsto chart.symm (𝓝 q) (𝓝 (chart.symm q)) := chart.symm.continuous.continuousAt.tendsto
  have R : chart.symm q=p := chart.symm_apply_apply p
  rw [R] at T
  have H' : ∀ᶠ z : (L × ℝ) in 𝓝 p, f z=g z := H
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

section Existence
variable [Nontrivial P] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

def nativeStateGate (C : (L × ℝ) ≃L[ℝ] TX P) (u : I → P) (B : Set (ExtState P E I))
    (f : L × ℝ → E) (p : L × ℝ) : Prop :=
  state (physExt u (f ∘ C.symm)) (C p) ∈ B

def initialState (u : I→P) (a b : P→E) (x : P) : ExtState P E I :=
  ((0,x),materialInitialExt u a b x,fderiv ℝ (materialInitialExt u a b) x)

omit [CompleteSpace P] [CompleteSpace E] [Nontrivial P] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
theorem native_state_gate_is_local (C : (L × ℝ) ≃L[ℝ] TX P) (u : I → P) (B : Set (ExtState P E I)) :
    GermLocal (nativeStateGate C u B) := by
  intro f g p H M
  have T : Tendsto C.symm (𝓝 (C p)) (𝓝 p) := by
    have Hc : Tendsto C.symm (𝓝 (C p)) (𝓝 (C.symm (C p))) :=
      C.symm.continuous.continuousAt.tendsto
    simpa only [C.symm_apply_apply] using Hc
  have H' : f ∘ C.symm =ᶠ[𝓝 (C p)] g ∘ C.symm := T.eventually H
  have W : ∀ᶠ z in 𝓝 (C p), ∀ i,
      readPartial (f ∘ C.symm) (transverseAxis (u i)) z =
        readPartial (g ∘ C.symm) (transverseAxis (u i)) z :=
    Filter.eventually_all.mpr (fun i => germ_partial H' (transverseAxis (u i)))
  have E : physExt u (f ∘ C.symm) =ᶠ[𝓝 (C p)] physExt u (g ∘ C.symm) := by
    filter_upwards [H',germ_partial H' evolutionAxis,W] with z a b c
    exact Prod.ext a (Prod.ext b (funext c))
  have S : state (physExt u (f ∘ C.symm)) (C p) =
      state (physExt u (g ∘ C.symm)) (C p) := by
    unfold state spaceDeriv
    rw [E.eq_of_nhds,E.fderiv_eq]
  unfold nativeStateGate at M ⊢
  rwa [←S]

theorem native_patch_from_joint_initial_germ
    (C : (L × ℝ) ≃L[ℝ] TX P) (Hchart : ∀ y : ℝ, (C (0,y)).1 = 0) (u : I→P) (F : CKLowerRhs P E I)
    (X₀ V₀ : P→E) (y : ℝ) (B : Set (ExtState P E I)) (BO : IsOpen B)
    (XH : AnalyticAt ℝ X₀ ((C (0,y)).2)) (VH : AnalyticAt ℝ V₀ ((C (0,y)).2))
    (R : AnalyticAt ℝ (flatRhs F) (readArgs u (initialState u X₀ V₀ ((C (0,y)).2))))
    (M : initialState u X₀ V₀ ((C (0,y)).2)∈B) :
    ∃ A : Patch (fun f p=>JointGood C u F X₀ V₀ f p ∧
      nativeStateGate C u B f p), A.y=y := by
  let : FiniteDimensional ℝ (P→L[ℝ]Ext E I):=
    Module.Finite.equiv LinearMap.toContinuousLinearMap
  let x:=(C (0,y)).2
  have Q : C (0,y)=((0:ℝ),x) := Prod.ext (Hchart y) rfl
  obtain ⟨X,AX,IX,IV,IS,HP⟩:=actual_material_second_order_CK_local_existence u F X₀ V₀ x XH VH R
  let f:=X ∘ C
  have E : f ∘ C.symm=X := by funext q;exact congrArg X (C.apply_symm_apply q)
  have T : Tendsto C (𝓝 ((0:L),y)) (𝓝 ((0:ℝ),x)) := Q ▸ C.continuous.continuousAt.tendsto
  have Tr : ∀ᶠ q : TX P in 𝓝 ((0:ℝ),x), q.1=0 →
      X q=X₀ q.2 ∧ readPartial X evolutionAxis q=V₀ q.2 := by
    have S : Tendsto Prod.snd (𝓝 ((0:ℝ),x)) (𝓝 x) := continuous_snd.continuousAt.tendsto
    filter_upwards [S.eventually IX,S.eventually IV] with q h j hq
    have J : (0,q.2)=q := Prod.ext hq.symm rfl
    rw [←J];exact ⟨h,j⟩
  have CB : ∀ᶠ q : TX P in 𝓝 ((0:ℝ),x),state (physExt u X) q∈B := by
    apply (state_analytic (physical_enlarged_analytic u AX)).continuousAt.tendsto
    apply BO.mem_nhds
    exact IS.symm ▸ M
  have N : ∀ᶠ q : (L × ℝ) in 𝓝 ((0:L),y),
      AnalyticAt ℝ f q ∧ JointGood C u F X₀ V₀ f q ∧ nativeStateGate C u B f q := by
    filter_upwards [T.eventually AX.eventually_analyticAt,T.eventually HP,T.eventually Tr,T.eventually CB]
      with q a p h b
    refine ⟨AnalyticAt.comp (f:=⇑C) (g:=X) a (C.analyticAt q),?_,?_⟩
    · unfold JointGood
      rw [E];exact ⟨p.1,p.2,h⟩
    · unfold nativeStateGate
      rw [E];exact b
  obtain ⟨r,hr,S⟩:=Metric.mem_nhds_iff.mp N
  have Bsub : box r y⊆ball ((0:L),y) r:=by
    intro q h
    exact show max (dist q.1 0) (dist q.2 y)<r from max_lt h.1 h.2
  exact ⟨⟨r,y,hr,f,fun q h=>(S (Bsub h)).1,fun q h=>(S (Bsub h)).2⟩,rfl⟩


theorem jointly_registered_CK_tube
    (C : (L × ℝ) ≃L[ℝ] TX P) (Hchart : ∀ y : ℝ, (C (0,y)).1 = 0)
    (u : I → P) (F : CKLowerRhs P E I) (a b : P → E)
    (B : Set (ExtState P E I)) (hB : IsOpen B)
    (Ha : ∀ y : ℝ, AnalyticAt ℝ a (C (0,y)).2)
    (Hb : ∀ y : ℝ, AnalyticAt ℝ b (C (0,y)).2)
    (Hf : ∀ y : ℝ, AnalyticAt ℝ (flatRhs F) (readArgs u (initialState u a b (C (0,y)).2)))
    (Hinit : ∀ y : ℝ, initialState u a b (C (0,y)).2 ∈ B)
    {T S : E → E}
    (cov : DeckCovariance (fun f q => JointGood C u F a b f q ∧ nativeStateGate C u B f q) T S) :
    ∃ r > (0 : ℝ), ∃ X : L × ℝ → E, ∀ q ∈ ball (0:L) r ×ˢ (univ : Set ℝ),
      AnalyticAt ℝ X q ∧ JointGood C u F a b X q ∧ nativeStateGate C u B X q ∧ X (deck q) = T (X q) := by
  let G f q := JointGood C u F a b f q ∧ nativeStateGate C u B f q
  have U : GermUnique G := by
    intro y f g hf hg hfg
    exact joint_glue_unique C Hchart u F a b y f g hf hg
      (hfg.mono fun _ h => ⟨h.1.1,h.2.1⟩)
  have S₀ : GermLocal G := fun f g q e h =>
    ⟨joint_glue_local C u F a b f g q e h.1, native_state_gate_is_local C u B f g q e h.2⟩
  have J (y : ℝ) : ∃ A : Patch G, A.y = y :=
    native_patch_from_joint_initial_germ C Hchart u F a b y B hB (Ha y) (Hb y) (Hf y) (Hinit y)
  obtain ⟨r,hr,hR⟩ := uniform_registered_circle cov J
  refine ⟨r,hr,glued G,?_⟩
  intro q hq
  have k := glued_is_good U S₀ q (hR hq)
  exact ⟨k.1,k.2.1,k.2.2,glue_true_deck U cov (hR hq)⟩
end Existence

#print axioms joint_glue_unique
#print axioms joint_glue_local
#print axioms native_patch_from_joint_initial_germ
#print axioms jointly_registered_CK_tube
end
end SAQG.Sections.Gravity.MaterialExterior.ParameterCircle
