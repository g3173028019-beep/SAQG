import CK.ActualGenericExistence
import CK.FirstOrderBridge
/-! Analytic Cauchy data of the manuscript's actual second-order system
produce a solution germ, not an externally supplied good patch. -/
namespace SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.AnalyticCK Filter Set ContinuousLinearMap
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {P E I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [Nontrivial P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype I]
  [FiniteDimensional ℝ (ClockState P (Ext E I))]

def materialInitialExt (u : I→P) (a b : P→E) (x : P) : Ext E I :=
  (a x,b x,fun i=>fderiv ℝ a x (u i))

theorem material_initial_ext_analytic (u : I→P) {a b : P→E} {x : P}
    (H : AnalyticAt ℝ a x) (J : AnalyticAt ℝ b x) :
    AnalyticAt ℝ (materialInitialExt u a b) x :=
  H.prod (J.prod (AnalyticAt.pi (fun i=>((ContinuousLinearMap.apply ℝ E (u i)).analyticAt _).comp H.fderiv)))

private theorem material_space_derivative_from_initial {a : P→E} {X : TX P→E} {y : P}
    (H : AnalyticAt ℝ X (0,y)) (D : (fun z=>X (0,z))=ᶠ[𝓝 y] a) (v : P) :
    readPartial X (transverseAxis v) (0,y)=fderiv ℝ a y v := by
  let L : P→L[ℝ]TX P:=ContinuousLinearMap.inr ℝ ℝ P
  have C : fderiv ℝ (fun z=>X (0,z)) y=fderiv ℝ X (0,y) ∘L L :=
    (H.differentiableAt.hasFDerivAt.comp y L.hasFDerivAt).fderiv
  have T := D.fderiv_eq (𝕜:=ℝ)
  rw [C] at T
  exact congrArg (fun L : P→L[ℝ]E=>L v) T

private theorem material_open_product_subset {x : P} {S : Set (TX P)} (H : S∈𝓝 ((0:ℝ),x))
    {R : Set P} (J : R∈𝓝 x) :
    ∃ a b O, (0:ℝ)∈Ioo a b ∧ IsOpen O ∧ x∈O ∧
      Ioo a b×ˢO ⊆ S ∧ O⊆R := by
  rw [nhds_prod_eq] at H
  obtain ⟨L,L0,Q,Q0,B⟩:=Filter.mem_prod_iff.mp H
  obtain ⟨a,b,T,M⟩:=mem_nhds_iff_exists_Ioo_subset.mp L0
  obtain ⟨O,E,K,X⟩:=mem_nhds_iff.mp (inter_mem Q0 J)
  exact ⟨a,b,O,T,K,X,(prod_mono M (E.trans inter_subset_left)).trans B,E.trans inter_subset_right⟩

theorem actual_material_second_order_CK_local_existence (u : I→P) (F : CKLowerRhs P E I)
    (a b : P→E) (x : P)
    (H : AnalyticAt ℝ a x) (J : AnalyticAt ℝ b x)
    (N : AnalyticAt ℝ (flatRhs F) (readArgs u ((0,x),materialInitialExt u a b x,fderiv ℝ (materialInitialExt u a b) x))) :
    ∃ X : TX P→E,AnalyticAt ℝ X (0,x) ∧
      ((fun y=>X (0,y))=ᶠ[𝓝 x] a) ∧
      ((fun y=>readPartial X evolutionAxis (0,y))=ᶠ[𝓝 x] b) ∧
      state (physExt u X) (0,x)=((0,x),materialInitialExt u a b x,fderiv ℝ (materialInitialExt u a b) x) ∧
      ∀ᶠ q in 𝓝 ((0:ℝ),x),
        CKSecondOrderAt u F X q ∧ AnalyticAt ℝ (flatRhs F) (readArgs u (state (physExt u X) q)) := by
  let Y₀ := materialInitialExt u a b
  have A₀ : AnalyticAt ℝ Y₀ x:=material_initial_ext_analytic u H J
  have F₀ : AnalyticAt ℝ (sysRhs u F) ((0,x),Y₀ x,fderiv ℝ Y₀ x) := system_rhs_analytic u F _ N
  obtain ⟨Y,YA,YJ,YP⟩:=actual_fully_nonlinear_CK_local_existence (sysRhs u F) Y₀ x A₀ F₀
  let X : TX P→E:=fun q=>(Y q).1
  let V : TX P→E:=fun q=>(Y q).2.1
  let W : I→TX P→E:=fun i q=>(Y q).2.2 i
  have YEq : enlarged X V W=Y := by funext q;change ((Y q).1,(Y q).2.1,fun i=>(Y q).2.2 i)=Y q;rcases Y q with ⟨e,v,w⟩;rfl
  let Lx : Ext E I→L[ℝ]E := ContinuousLinearMap.fst ℝ E (E×(I→E))
  let Lv : Ext E I→L[ℝ]E := (ContinuousLinearMap.fst ℝ E (I→E)).comp (ContinuousLinearMap.snd ℝ E (E×(I→E)))
  let Lw : I→Ext E I→L[ℝ]E := fun i=>
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ E (I→E)).comp (ContinuousLinearMap.snd ℝ E (E×(I→E))))
  have R {q : TX P} (K : AnalyticAt ℝ Y q) :
      AnalyticAt ℝ X q ∧ AnalyticAt ℝ V q ∧ ∀ i,AnalyticAt ℝ (W i) q :=
    ⟨(Lx.analyticAt _).comp K,(Lv.analyticAt _).comp K,fun i=>((Lw i).analyticAt _).comp K⟩
  have T : ∀ᶠ q in 𝓝 ((0:ℝ),x),
      AnalyticAt ℝ X q ∧ (∀ i,AnalyticAt ℝ (W i) q) ∧ CKFirstOrderAt u F X V W q := by
    filter_upwards [YA.eventually_analyticAt,YP] with q y h
    have B := R y
    exact ⟨B.1,B.2.2,(enlarged_satisfies_original_iff u F B.1 B.2.1 B.2.2).mp (YEq.symm ▸ h)⟩
  have D : (fun y=>X (0,y))=ᶠ[𝓝 x] a := YJ.mono fun _ h=>congrArg Prod.fst h
  have G : ∀ᶠ y in 𝓝 x,∀ i,W i (0,y)=fderiv ℝ a y (u i) :=
    YJ.mono fun _ h i=>congrArg (fun w : Ext E I=>w.2.2 i) h
  obtain ⟨l,r,O,Z,OO,xO,U,O₀⟩:=material_open_product_subset T (G.and D.eventually_nhds)
  have PZ (t : ℝ) (ht : t∈Ioo l r) (p : P) (hp : p∈O) := U (show (t,p)∈Ioo l r×ˢO from ⟨ht,hp⟩)
  have RR := original_ck_first_to_second u F OO Z
    (fun t ht p hp=>(PZ t ht p hp).1)
    (fun t ht p hp i=>((PZ t ht p hp).2.1 i).differentiableAt)
    (fun t ht p hp=>(PZ t ht p hp).2.2) (fun p hp i=>
      ((O₀ hp).1 i).trans (material_space_derivative_from_initial (PZ 0 Z p hp).1 (O₀ hp).2 (u i)).symm)
  have Mem : Ioo l r×ˢO∈𝓝 ((0:ℝ),x):=(isOpen_Ioo.prod OO).mem_nhds ⟨Z,xO⟩
  have L : ∀ᶠ q in 𝓝 ((0:ℝ),x),
      (∀ i,W i q=readPartial X (transverseAxis (u i)) q) ∧ CKSecondOrderAt u F X q :=
    (show ∀ᶠ q in 𝓝 ((0:ℝ),x), q ∈ Ioo l r×ˢO from Mem).mono
      fun q h=>RR q.1 h.1 q.2 h.2
  have EqY : physExt u X=ᶠ[𝓝 ((0:ℝ),x)] Y := by
    filter_upwards [L,T] with q hw hp
    rw [←YEq]
    exact Prod.ext rfl (Prod.ext hp.2.2.1 (funext fun i=>(hw.1 i).symm))
  have Dstate : state (physExt u X)=ᶠ[𝓝 ((0:ℝ),x)] state Y := by
    filter_upwards [EqY,EqY.fderiv (𝕜:=ℝ)] with q e d
    change (q,physExt u X q,spaceDeriv (physExt u X) q)=(q,Y q,spaceDeriv Y q)
    have L : spaceDeriv (physExt u X) q=spaceDeriv Y q := by unfold spaceDeriv;rw [d]
    exact Prod.ext rfl (Prod.ext e L)
  have DA : AnalyticAt ℝ (fun q=>readArgs u (state Y q)) (0,x) :=
    (rhs_arguments_analytic u _).comp (state_analytic YA)
  have I₀ : state Y (0,x)=((0,x),Y₀ x,fderiv ℝ Y₀ x) := by
    apply Prod.ext;rfl
    exact Prod.ext YJ.eq_of_nhds (by
      let i : P→L[ℝ]TX P:=ContinuousLinearMap.inr ℝ ℝ P
      have E := (YA.differentiableAt.hasFDerivAt.comp x i.hasFDerivAt).fderiv
      exact E.symm.trans (YJ.fderiv_eq (𝕜:=ℝ)))
  have AG : ∀ᶠ q in 𝓝 ((0:ℝ),x),AnalyticAt ℝ (flatRhs F) (readArgs u (state Y q)) := by
    have c := DA.continuousAt.tendsto
    rw [I₀] at c
    exact c.eventually N.eventually_analyticAt
  have Vₛ : (fun y=>readPartial X evolutionAxis (0,y))=ᶠ[𝓝 x] b := by
    let i : P→L[ℝ]TX P:=ContinuousLinearMap.inr ℝ ℝ P
    filter_upwards [i.continuous.continuousAt.tendsto.eventually T,YJ] with y EQ h
    exact EQ.2.2.1.trans (congrArg (fun z : Ext E I=>z.2.1) h)
  refine ⟨X,(R YA).1,D,Vₛ,Dstate.eq_of_nhds.trans I₀,?_⟩
  filter_upwards [L,Dstate,AG] with q e d g
  exact ⟨e.2,d.symm ▸ g⟩

#print axioms material_initial_ext_analytic
#print axioms actual_material_second_order_CK_local_existence
end
end SAQG.Sections.Gravity.MaterialCKFirstOrder
