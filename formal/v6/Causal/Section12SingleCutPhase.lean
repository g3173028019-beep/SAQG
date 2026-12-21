import Causal.Section12PhysicalPhase
/-! Select one strictly positive reference width once, before varying any
neighbor: both slope and distance of actual neighboring tips are irrelevant to
the actual inherited phase at a fixed marked cut. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 470000
structure SlopeAnchors where
  cut : (ℝ×ℝ)→ShellEdge→ℝ
  outer : (ℝ×ℝ)→(ℝ×ℝ)→Bool→Fin 3→ℝ
def SlopeAnchors.step (A : SlopeAnchors) (p q : ℝ×ℝ) : RegisteredOpenHinge→ℝ
  | .old e=> -A.cut p e | .new e=> A.cut q e | .side b k=>A.outer p q b k
def oldCut (J : JunctionArgs) : ℝ×ℝ := (J.1.1.1-J.2.1,J.1.1.2-J.2.1*J.1.2.1)
def newCut (J : JunctionArgs) : ℝ×ℝ := (J.1.1.1+J.2.2,J.1.1.2+J.2.2*J.1.2.2)
def sourceG (A : SlopeAnchors) (ε c : ℝ) (p : ℝ×ℝ) : CutCoordinates→ℝ :=
  outgoingPhase (matrixAt (p.1-ε) p.1 p.2 p.2 c (A.step (p.1-ε,p.2) p))
def standardIncoming (P : JunctionArgs×ℝ) : JunctionArgs := ((P.1.1.1,(0,P.1.1.2.2)),(P.2,P.1.2.2))

theorem single_cut_inherited : ∃ ε : ℝ,0<ε ∧ ∀ᶠ J : JunctionArgs in 𝓝 baseJunction,
    0<J.2.1→0<J.2.2→∀ c : ℝ,0<c→∀ A : SlopeAnchors,∀ q : CutCoordinates,
    outgoingPhase (matrixL J c (A.step (oldCut J) J.1.1)) q=sourceG A ε c J.1.1 q ∧
    incomingPhase (matrixR J c (A.step J.1.1 (newCut J))) q= -sourceG A ε c J.1.1 q := by
  let P₀ : JunctionArgs×ℝ:=(baseJunction,0)
  have S : Tendsto standardIncoming (𝓝 P₀) (𝓝 baseJunction) :=
    (show Continuous standardIncoming by unfold standardIncoming;fun_prop).continuousAt
  have U:=S.eventually true_two_slope_phases
  have prod : 𝓝 P₀=(𝓝 baseJunction)×ˢ(𝓝 (0:ℝ)) := nhds_prod_eq
  rw [prod] at U
  obtain ⟨j,J,b,B,O⟩:=Filter.eventually_prod_iff.mp U
  obtain ⟨ε,be,he⟩:=((B.filter_mono (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  have pos : 0<ε:=he
  refine ⟨ε,pos,?_⟩
  filter_upwards [true_two_slope_phases,J] with x F G W V c h A q
  let left:=A.step (oldCut x) x.1.1;let right:=A.step x.1.1 (newCut x)
  let ref:=A.step (x.1.1.1-ε,x.1.1.2) x.1.1
  have H:= (F W V c h left right (by intro e;simp [left,right,SlopeAnchors.step])).2.2 q
  have K:= (O G be pos V c h ref right (by intro e;simp [ref,right,SlopeAnchors.step])).2.2 q
  have K' : sourceG A ε c x.1.1 q+incomingPhase (matrixR x c right) q=0 := by
    simpa only [standardIncoming,matrixL,matrixR,mul_zero,sub_zero,sourceG,ref] using K
  change outgoingPhase (matrixL x c left) q=_ ∧ incomingPhase (matrixR x c right) q=_
  constructor <;> linarith only [H,K']

#print axioms single_cut_inherited
end
end SAQG.Causal.FacetTransport
