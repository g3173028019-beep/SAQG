import CK.AnalyticLaunchFamily
import CK.AffineGlue
/-! Analytic continuation of a measured regular launch branch along the
actual full angular circle. The distinguished reference velocity is
continued through real implicit row solutions, and exact covariance
gives the registered velocity return. -/
namespace SAQG.AnalyticCK
open Filter Set ContinuousLinearMap
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {P E Q : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem actual_launch_row_local_injection (F : P×E→Q) (p : P) (v : E) (B : E≃L[ℝ]Q)
    (HF : AnalyticAt ℝ F (p,v))
    (G : (fderiv ℝ F (p,v)).comp (ContinuousLinearMap.inr ℝ P E)=B.toContinuousLinearMap) :
    ∃ s ∈ 𝓝 (p,v),Set.InjOn (fun z : P×E=>(z.1,F z)) s := by
  let T : P×E→P×Q := fun z=>(z.1,F z)
  let L := (fderiv ℝ F (p,v)).comp (ContinuousLinearMap.inl ℝ P E)
  let J := analyticLaunchBlock L B
  have Tana : AnalyticAt ℝ T (p,v) := analyticAt_fst.prod HF
  have Deriv : fderiv ℝ T (p,v)=J.toContinuousLinearMap := by
    have D := ((ContinuousLinearMap.fst ℝ P E).hasFDerivAt.prodMk HF.differentiableAt.hasFDerivAt).fderiv
    change fderiv ℝ T (p,v)=_ at D
    rw [D]
    apply ContinuousLinearMap.ext;intro z
    apply Prod.ext
    · rfl
    · have Z : (fderiv ℝ F (p,v)) z=
          (fderiv ℝ F (p,v)) (z.1,0)+(fderiv ℝ F (p,v)) (0,z.2) := by
        rw [←map_add];congr 1;simp
      have S := congrArg (fun M : E→L[ℝ]Q=>M z.2) G
      exact Z.trans (congrArg (fun y=>(fderiv ℝ F (p,v)) (z.1,0)+y) S)
  have TJ : HasStrictFDerivAt T J.toContinuousLinearMap (p,v) := Deriv ▸ Tana.hasStrictFDerivAt
  let O := TJ.toOpenPartialHomeomorph T
  exact ⟨O.source,O.open_source.mem_nhds TJ.mem_toOpenPartialHomeomorph_source,O.injOn⟩

#print axioms actual_launch_row_local_injection
end
end SAQG.AnalyticCK

namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK Filter Set Metric ContinuousLinearMap
open scoped Topology
noncomputable section
set_option maxHeartbeats 1450000
set_option linter.unusedSectionVars false
variable {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]

def measuredLaunchGood (F : LiftedTube×E→Q) (r : LiftedTube→Q) (seed : ℝ→E)
    (V : LiftedTube→E) (q : LiftedTube) : Prop :=
  F (q,V q)=r q ∧ (q.1=0→V q=seed q.2)

def measuredLaunchRegular (F : LiftedTube×E→Q) (r : LiftedTube→Q) (seed : ℝ→E)
    (y : ℝ) : Prop :=
  AnalyticAt ℝ F (((0:Lateral),y),seed y) ∧ AnalyticAt ℝ r (0,y) ∧
    F ((0,y),seed y)=r (0,y) ∧
    ∃ D : E≃L[ℝ]Q, (fderiv ℝ F ((0,y),seed y)).comp (ContinuousLinearMap.inr ℝ LiftedTube E)=D.toContinuousLinearMap

theorem original_measured_launch_angular_patch
    (F : LiftedTube×E→Q) (r : LiftedTube→Q) (seed : ℝ→E)
    (S : Continuous seed) (A : ∀ y : ℝ,measuredLaunchRegular F r seed y) (y : ℝ) :
    ∃ W : MaterialAnalyticCauchyPatch (measuredLaunchGood F r seed),W.y=y := by
  let p : LiftedTube:=(0,y)
  obtain ⟨f,rA,eq,c,cEq⟩ := A y
  obtain ⟨V,VA,V0,PV,_⟩ := actual_analytic_launch_family F r p (seed y) c f rA eq cEq
  obtain ⟨U,U0,I⟩:=actual_launch_row_local_injection F p (seed y) c f cEq
  have T : Tendsto (fun l : ℝ=>((0:Lateral),l)) (𝓝 y) (𝓝 p) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have T1 : Tendsto (fun l : ℝ=>(((0:Lateral),l),V (0,l))) (𝓝 y) (𝓝 (p,seed y)) := by
    have q := T.prodMk (VA.continuousAt.tendsto.comp T)
    rw [V0] at q
    simpa only [nhds_prod_eq,Function.comp_apply] using q
  have T2 : Tendsto (fun l : ℝ=>(((0:Lateral),l),seed l)) (𝓝 y) (𝓝 (p,seed y)) :=
    by simpa only [nhds_prod_eq] using T.prodMk S.continuousAt.tendsto
  have Trace : ∀ᶠ l in 𝓝 y,V (0,l)=seed l := by
    filter_upwards [T1.eventually (show ∀ᶠ a in 𝓝 (p,seed y),a∈U from U0),
      T2.eventually (show ∀ᶠ a in 𝓝 (p,seed y),a∈U from U0),T.eventually PV] with l pV pS e
    exact congrArg (fun z : LiftedTube×E=>z.2) (I pV pS (Prod.ext rfl (e.trans (A l).2.2.1.symm)))
  have N : ∀ᶠ q : LiftedTube in 𝓝 p,AnalyticAt ℝ V q ∧ measuredLaunchGood F r seed V q := by
    have C : Tendsto Prod.snd (𝓝 p) (𝓝 y) := continuous_snd.continuousAt.tendsto
    filter_upwards [VA.eventually_analyticAt,PV,C.eventually Trace] with q a e s
    refine ⟨a,e,?_⟩
    intro z
    have l : ((0:Lateral),q.2)=q := Prod.ext z.symm rfl
    rw [←l];exact s
  obtain ⟨ρ,Pρ,J⟩:=Metric.mem_nhds_iff.mp N
  have H : materialCauchyBox ρ y⊆ball p ρ := by
    intro q h
    exact show max (dist q.1 0) (dist q.2 y)<ρ from max_lt h.1 h.2
  exact ⟨⟨ρ,y,Pρ,V,fun q h=>(J (H h)).1,fun q h=>(J (H h)).2⟩,rfl⟩

theorem original_measured_launch_unique_germ
    (F : LiftedTube×E→Q) (r : LiftedTube→Q) (seed : ℝ→E)
    (A : ∀ y : ℝ,measuredLaunchRegular F r seed y) :
    MaterialGermUnique (measuredLaunchGood F r seed) := by
  intro y V W a b M
  let q : LiftedTube:=(0,y)
  have v : V q=seed y := M.self_of_nhds.1.2 rfl
  have w : W q=seed y := M.self_of_nhds.2.2 rfl
  obtain ⟨f,rA,eq,c,cEq⟩:=A y
  obtain ⟨U,U0,I⟩:=actual_launch_row_local_injection F q (seed y) c f cEq
  have Vt : Tendsto (fun t=>(t,V t)) (𝓝 q) (𝓝 (q,seed y)) := by
    rw [←v]
    exact (continuousAt_id.prodMk a.continuousAt).tendsto
  have Wt : Tendsto (fun t=>(t,W t)) (𝓝 q) (𝓝 (q,seed y)) := by
    rw [←w]
    exact (continuousAt_id.prodMk b.continuousAt).tendsto
  filter_upwards [Vt.eventually (show ∀ᶠ t in 𝓝 (q,seed y),t∈U from U0),
    Wt.eventually (show ∀ᶠ t in 𝓝 (q,seed y),t∈U from U0),M] with t v w m
  exact congrArg (fun z : LiftedTube×E=>z.2) (I v w (Prod.ext rfl (m.1.1.trans m.2.1.symm)))

theorem original_measured_launch_full_circle
    (F : LiftedTube×E→Q) (r : LiftedTube→Q) (seed : ℝ→E)
    (S : Continuous seed) (A : ∀ y : ℝ,measuredLaunchRegular F r seed y)
    (T : E→L[ℝ]E) (TT : Function.Involutive T)
    (D : ∀ q v,F (materialAngularDeck q,T v)=F (q,v))
    (R : ∀ q,r (materialAngularDeck q)=r q)
    (Sd : ∀ y,seed (y+2*Real.pi)=T (seed y)) :
    ∃ (ρ : ℝ) (V : LiftedTube→E),0<ρ ∧
      ∀ q∈ball (0:Lateral) ρ×ˢ(univ:Set ℝ),AnalyticAt ℝ V q ∧
        measuredLaunchGood F r seed V q ∧ V (materialAngularDeck q)=T (V q) := by
  have BD (q : LiftedTube) : materialAngularDeckBack (materialAngularDeck q)=q := by
    rcases q with ⟨p,y⟩;simp [materialAngularDeck,materialAngularDeckBack]
  have DB (q : LiftedTube) : materialAngularDeck (materialAngularDeckBack q)=q := by
    rcases q with ⟨p,y⟩;simp [materialAngularDeck,materialAngularDeckBack]
  have RD (q : LiftedTube) : r (materialAngularDeckBack q)=r q := by rw [←R,DB]
  have SD (y : ℝ) : seed (y-2*Real.pi)=T (seed y) := by
    have e:=Sd (y-2*Real.pi)
    rw [sub_add_cancel] at e
    rw [e,TT]
  let G:=measuredLaunchGood F r seed
  have C : AnalyticDeckCovariance G T T := by
    refine ⟨fun _=>T.analyticAt _,fun _=>T.analyticAt _,?_,?_⟩
    · intro V q H
      have eq : (T ∘ V ∘ materialAngularDeckBack) (materialAngularDeck q)=T (V q) := congrArg (T ∘ V) (BD q)
      refine ⟨?_,?_⟩
      · rw [eq,D,R];exact H.1
      · intro h;rw [eq];exact ((congrArg T (H.2 h))).trans (Sd q.2).symm
    · intro V q H
      have eq : (T ∘ V ∘ materialAngularDeck) (materialAngularDeckBack q)=T (V q) := congrArg (T ∘ V) (DB q)
      refine ⟨?_,?_⟩
      · rw [eq,RD]
        have B := (D (materialAngularDeckBack q) (T (V q)))
        rw [DB,TT] at B
        exact B.symm.trans H.1
      · intro h;rw [eq];exact (congrArg T (H.2 h)).trans (SD q.2).symm
  have U := original_measured_launch_unique_germ F r seed A
  have L : MaterialGoodGermLocal G := by
    intro V W q eq H
    change measuredLaunchGood F r seed W q
    unfold measuredLaunchGood
    rw [←eq.eq_of_nhds];exact H
  obtain ⟨ρ,Pρ,J⟩:=analytic_CK_uniform_full_circle C (original_measured_launch_angular_patch F r seed S A)
  refine ⟨ρ,gluedCauchy G,Pρ,?_⟩
  intro q h
  have P := original_CK_analytic_glue U L q (J h)
  exact ⟨P.1,P.2,analytic_CK_glue_true_deck U C (J h)⟩

#print axioms original_measured_launch_angular_patch
#print axioms original_measured_launch_unique_germ
#print axioms original_measured_launch_full_circle
end
end SAQG.Sections.Gravity.MaterialExterior
