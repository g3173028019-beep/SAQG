import Causal.Section12TiltedLengthJet
/-! Native, strict frozen-shell angle transfer at each tilted exterior hinge. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 450000
private theorem anyTableProjectionJet
    (f g : ℝ→TentVertex→TentVertex→ℝ) (H : ∀ i j, MiddleFirstJet (fun t => f t i j) (fun t => g t i j))
    (h : RegisteredOpenHinge) (r s : TentVertex) (N : registeredExteriorTangentDetOf (g 0) h≠0) :
    MiddleFirstJet (fun t => registeredExteriorGramOf (f t) h r s)
      (fun t => registeredExteriorGramOf (g t) h r s) := by
  let b := h.base
  let i := TentVertex.shell h.edge.first
  let j := TentVertex.shell h.edge.second
  have P (u v : TentVertex) : MiddleFirstJet (fun t => apexGram (f t) b u v)
      (fun t => apexGram (g t) b u v) := ((H b u).add (H b v)).sub (H u v) |>.div
          (MiddleFirstJet.const 2) (by norm_num)
  have D := ((P i i).mul (P j j)).sub ((P i j).mul (P i j))
  have N' : apexGram (g 0) b i i*apexGram (g 0) b j j-apexGram (g 0) b i j*apexGram (g 0) b i j≠0 := by
    simpa only [registeredExteriorTangentDetOf,apexGram,b,i,j,pow_two] using N
  have A := ((P j j).mul (P r i)).mul (P i s)
  have B := (P i j).mul (((P r i).mul (P j s)).add ((P r j).mul (P i s)))
  have C := ((P i i).mul (P r j)).mul (P j s)
  simpa only [registeredExteriorGramOf,apexGram,b,i,j,pow_two] using
    (P r s).sub (((A.sub B).add C).div D N')

theorem anySignedGramJet
    {u v g u' v' g' : ℝ→ℝ}
    (J : MiddleFirstJet u u') (K : MiddleFirstJet v v') (L : MiddleFirstJet g g')
    (U : 0<u' 0) (V : 0<v' 0) (D : 0<(g' 0)^2-u' 0*v' 0) :
    MiddleFirstJet (fun t => canonicalGramTurn (u t) (v t) (g t))
      (fun t => canonicalGramTurn (u' t) (v' t) (g' t)) := by
  obtain ⟨eu,du,HU,HU'⟩ := J
  obtain ⟨ev,dv,HV,HV'⟩ := K
  obtain ⟨eg,dg,HG,HG'⟩ := L
  have A := canonical_gram_turn_derivative (by rwa [eu]) (by rwa [ev])
    (by rwa [eu,ev,eg]) HU HV HG
  have B := canonical_gram_turn_derivative U V D HU' HV' HG'
  rw [eu,ev,eg] at A
  exact ⟨by simp only [eu,ev,eg],_,A,B⟩


theorem TiltStep.boundary_jet (D : TiltStep) (B : ExteriorBranchAt D.table) (α : RegisteredOpenHinge→ℝ)
    (h : RegisteredOpenHinge) : MiddleFirstJet (fun t=>middleFlatRegisteredTurn (D.sq t) α h)
      (fun t=>registeredExteriorTurn α (D.frozen t) h) := by
  let g:=fun t=>referenceVaried (D.frozen t)
  have N : registeredExteriorTangentDetOf (g 0) h≠0 := by
    simpa only [g,TiltStep.frozen,north_line_zero,registeredExteriorTangentDet] using (B h).1.ne'
  have J (i j : TentVertex):=anyTableProjectionJet D.sq g D.frozen_jet h i j N
  unfold middleFlatRegisteredTurn registeredExteriorTurn
  apply (MiddleFirstJet.const (α h)).add
  apply MiddleFirstJet.sum
  intro s hs
  obtain ⟨U,V,G⟩:=(B h).2 s hs
  exact anySignedGramJet (J _ _) (J _ _) (J _ _)
    (by simpa only [g,registeredExteriorGram,TiltStep.frozen,north_line_zero] using U)
    (by simpa only [g,registeredExteriorGram,TiltStep.frozen,north_line_zero] using V)
    (by simpa only [g,registeredExteriorGram,TiltStep.frozen,north_line_zero] using G)

#print axioms anySignedGramJet
#print axioms TiltStep.boundary_jet
end
end SAQG.Causal.FacetTransport
