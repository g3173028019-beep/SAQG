import CK.LaunchDeckGluing
import Gravity.MaterialCKParameterCircleTopology
/-! The analytic algebraic launch selector and its registered return
extend to the actual passive preparation parameters as lateral
coordinates. The parameters are not differentiated in physical rows. -/
namespace SAQG.Sections.Gravity.MaterialExterior.ParameterCircle
open SAQG.AnalyticCK Filter Set Metric ContinuousLinearMap
open scoped Topology
noncomputable section
set_option maxHeartbeats 1450000
set_option linter.unusedSectionVars false
variable {L E Q : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]

def jointLaunchGood (F : (L×ℝ)×E→Q) (r : (L×ℝ)→Q) (seed : ℝ→E)
    (V : (L×ℝ)→E) (q : (L×ℝ)) : Prop :=
  F (q,V q)=r q ∧ (q.1=0→V q=seed q.2)

def jointLaunchRegular (F : (L×ℝ)×E→Q) (r : (L×ℝ)→Q) (seed : ℝ→E)
    (y : ℝ) : Prop :=
  AnalyticAt ℝ F (((0:L),y),seed y) ∧ AnalyticAt ℝ r (0,y) ∧
    F ((0,y),seed y)=r (0,y) ∧
    ∃ D : E≃L[ℝ]Q, (fderiv ℝ F ((0,y),seed y)).comp (ContinuousLinearMap.inr ℝ (L×ℝ) E)=D.toContinuousLinearMap

theorem actual_joint_launch_angular_patch
    (F : (L×ℝ)×E→Q) (r : (L×ℝ)→Q) (seed : ℝ→E)
    (S : Continuous seed) (A : ∀ y : ℝ,jointLaunchRegular F r seed y) (y : ℝ) :
    ∃ W : Patch (jointLaunchGood F r seed),W.y=y := by
  let p : (L×ℝ):=(0,y)
  obtain ⟨f,rA,eq,c,cEq⟩ := A y
  obtain ⟨V,VA,V0,PV,_⟩ := actual_analytic_launch_family F r p (seed y) c f rA eq cEq
  obtain ⟨U,U0,I⟩:=actual_launch_row_local_injection F p (seed y) c f cEq
  have T : Tendsto (fun l : ℝ=>((0:L),l)) (𝓝 y) (𝓝 p) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have T1 : Tendsto (fun l : ℝ=>(((0:L),l),V (0,l))) (𝓝 y) (𝓝 (p,seed y)) := by
    have q := T.prodMk (VA.continuousAt.tendsto.comp T)
    rw [V0] at q
    simpa only [nhds_prod_eq,Function.comp_apply] using q
  have T2 : Tendsto (fun l : ℝ=>(((0:L),l),seed l)) (𝓝 y) (𝓝 (p,seed y)) :=
    by simpa only [nhds_prod_eq] using T.prodMk S.continuousAt.tendsto
  have Trace : ∀ᶠ l in 𝓝 y,V (0,l)=seed l := by
    filter_upwards [T1.eventually (show ∀ᶠ a in 𝓝 (p,seed y),a∈U from U0),
      T2.eventually (show ∀ᶠ a in 𝓝 (p,seed y),a∈U from U0),T.eventually PV] with l pV pS e
    exact congrArg (fun z : (L×ℝ)×E=>z.2) (I pV pS (Prod.ext rfl (e.trans (A l).2.2.1.symm)))
  have N : ∀ᶠ q : (L×ℝ) in 𝓝 p,AnalyticAt ℝ V q ∧ jointLaunchGood F r seed V q := by
    have C : Tendsto Prod.snd (𝓝 p) (𝓝 y) := continuous_snd.continuousAt.tendsto
    filter_upwards [VA.eventually_analyticAt,PV,C.eventually Trace] with q a e s
    refine ⟨a,e,?_⟩
    intro z
    have l : ((0:L),q.2)=q := Prod.ext z.symm rfl
    rw [←l];exact s
  obtain ⟨ρ,Pρ,J⟩:=Metric.mem_nhds_iff.mp N
  have H : box ρ y⊆ball p ρ := by
    intro q h
    exact show max (dist q.1 0) (dist q.2 y)<ρ from max_lt h.1 h.2
  exact ⟨⟨ρ,y,Pρ,V,fun q h=>(J (H h)).1,fun q h=>(J (H h)).2⟩,rfl⟩

theorem actual_joint_launch_unique_germ
    (F : (L×ℝ)×E→Q) (r : (L×ℝ)→Q) (seed : ℝ→E)
    (A : ∀ y : ℝ,jointLaunchRegular F r seed y) :
    GermUnique (jointLaunchGood F r seed) := by
  intro y V W a b M
  let q : (L×ℝ):=(0,y)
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
  exact congrArg (fun z : (L×ℝ)×E=>z.2) (I v w (Prod.ext rfl (m.1.1.trans m.2.1.symm)))

theorem actual_joint_launch_full_circle
    (F : (L×ℝ)×E→Q) (r : (L×ℝ)→Q) (seed : ℝ→E)
    (S : Continuous seed) (A : ∀ y : ℝ,jointLaunchRegular F r seed y)
    (T : E→L[ℝ]E) (TT : Function.Involutive T)
    (D : ∀ q v,F (deck q,T v)=F (q,v))
    (R : ∀ q,r (deck q)=r q)
    (Sd : ∀ y,seed (y+2*Real.pi)=T (seed y)) :
    ∃ (ρ : ℝ) (V : (L×ℝ)→E),0<ρ ∧
      ∀ q∈ball (0:L) ρ×ˢ(univ:Set ℝ),AnalyticAt ℝ V q ∧
        jointLaunchGood F r seed V q ∧ V (deck q)=T (V q) := by
  have BD (q : (L×ℝ)) : deckBack (deck q)=q := by
    rcases q with ⟨p,y⟩;simp [deck,deckBack]
  have DB (q : (L×ℝ)) : deck (deckBack q)=q := by
    rcases q with ⟨p,y⟩;simp [deck,deckBack]
  have RD (q : (L×ℝ)) : r (deckBack q)=r q := by rw [←R,DB]
  have SD (y : ℝ) : seed (y-2*Real.pi)=T (seed y) := by
    have e:=Sd (y-2*Real.pi)
    rw [sub_add_cancel] at e
    rw [e,TT]
  let G:=jointLaunchGood F r seed
  have C : DeckCovariance G T T := by
    refine ⟨fun _=>T.analyticAt _,fun _=>T.analyticAt _,?_,?_⟩
    · intro V q H
      have eq : (T ∘ V ∘ deckBack) (deck q)=T (V q) := congrArg (T ∘ V) (BD q)
      refine ⟨?_,?_⟩
      · rw [eq,D,R];exact H.1
      · intro h;rw [eq];exact ((congrArg T (H.2 h))).trans (Sd q.2).symm
    · intro V q H
      have eq : (T ∘ V ∘ deck) (deckBack q)=T (V q) := congrArg (T ∘ V) (DB q)
      refine ⟨?_,?_⟩
      · rw [eq,RD]
        have B := (D (deckBack q) (T (V q)))
        rw [DB,TT] at B
        exact B.symm.trans H.1
      · intro h;rw [eq];exact (congrArg T (H.2 h)).trans (SD q.2).symm
  have U := actual_joint_launch_unique_germ F r seed A
  have L : GermLocal G := by
    intro V W q eq H
    change jointLaunchGood F r seed W q
    unfold jointLaunchGood
    rw [←eq.eq_of_nhds];exact H
  obtain ⟨ρ,Pρ,J⟩:=uniform_registered_circle C (actual_joint_launch_angular_patch F r seed S A)
  refine ⟨ρ,glued G,Pρ,?_⟩
  intro q h
  have P := glued_is_good U L q (J h)
  exact ⟨P.1,P.2,glue_true_deck U C (J h)⟩

#print axioms actual_joint_launch_angular_patch
#print axioms actual_joint_launch_unique_germ
#print axioms actual_joint_launch_full_circle
end
end SAQG.Sections.Gravity.MaterialExterior.ParameterCircle
