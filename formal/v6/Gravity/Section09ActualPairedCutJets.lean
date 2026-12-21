import Gravity.Section09ActualCovariantLowerJet
import Gravity.Section09ActualCramerJet

/-! Turn the actual cut-jet agreement into agreement of the paired normal
readouts and their genuine first, mixed second and spatial second partials. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.AnalyticCK SAQG.Quantum.CompactReference
open Set
open scoped ContDiff Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

theorem analyticAt_of_material_tangent {F : TX W→Tangent} {q : TX W}
    (h : AnalyticTangent F q) : AnalyticAt ℝ F q :=
  (AnalyticAt.pi h.1).prod h.2

private theorem real_pi_jet_apply {F : TX W→Laboratory} {q : TX W}
    (n : ℕ) (i : Fin 5) (aF : AnalyticAt ℝ F q) :
    jet eₜ n (fun z=>F z i) q=jet eₜ n F q i := by
  let π : Laboratory→L[ℝ]ℝ := ContinuousLinearMap.proj i
  unfold jet
  change iteratedFDeriv ℝ n (π ∘ F) q (fun _=>eₜ)=_
  rw [π.iteratedFDeriv_comp_left aF.contDiffAt le_rfl]
  rfl

theorem material_tangent_cut_jet_assemble {S : Set W} {F G : TX W→Tangent} {n : ℕ}
    (h1 : ∀ i,MaterialSameCutJets S (fun z=>(F z).1 i) (fun z=>(G z).1 i) n)
    (h2 : MaterialSameCutJets S (fun z=>(F z).2) (fun z=>(G z).2) n)
    (aF : ∀ x∈S,AnalyticTangent F (0,x)) (aG : ∀ x∈S,AnalyticTangent G (0,x)) :
    MaterialSameCutJets S F G n := by
  have a1F (x : W) (hx : x∈S) : AnalyticAt ℝ (fun z=>(F z).1) (0,x) :=
    AnalyticAt.pi (aF x hx).1
  have a1G (x : W) (hx : x∈S) : AnalyticAt ℝ (fun z=>(G z).1) (0,x) :=
    AnalyticAt.pi (aG x hx).1
  have h : MaterialSameCutJets S (fun z=>(F z).1) (fun z=>(G z).1) n := by
    intro k hk x hx
    funext i
    exact (real_pi_jet_apply k i (a1F x hx)).symm.trans
      ((h1 i k hk x hx).trans (real_pi_jet_apply k i (a1G x hx)))
  exact h.prod h2 a1F a1G (fun x hx=>(aF x hx).2) (fun x hx=>(aG x hx).2)

private theorem target_pair_normal_read_analytic (κ : ℝ) (z : Tangent×Tangent) :
    AnalyticAt ℝ (fun p : Tangent×Tangent=> -2*targetPair κ p.1 p.2) z := by
  have A : AnalyticAt ℝ (Prod.fst : Tangent×Tangent→Tangent) z := analyticAt_fst
  have B : AnalyticAt ℝ (Prod.snd : Tangent×Tangent→Tangent) z := analyticAt_snd
  have K {G : Tangent×Tangent→Tangent} (h : AnalyticAt ℝ G z) : AnalyticTangent G z := by
    have lab : AnalyticAt ℝ (fun x=>(G x).1) z := analyticAt_fst.comp h
    refine ⟨?_,analyticAt_snd.comp h⟩
    intro i
    let L : Laboratory→L[ℝ]ℝ := ContinuousLinearMap.proj i
    exact (L.analyticAt _).comp lab
  exact (analyticAt_const (v:=(-2:ℝ))).mul (targetPair_analytic κ (K A) (K B))

theorem original_actual_pairing_lower_cut_jets {S : Set W} {X X' Y Y' : TX W→Tangent}
    {n : ℕ} (κ : ℝ)
    (LX : MaterialSameCutJets S X X' n) (LY : MaterialSameCutJets S Y Y' n)
    (AX : ∀ x∈S,AnalyticTangent X (0,x)) (AX' : ∀ x∈S,AnalyticTangent X' (0,x))
    (AY : ∀ x∈S,AnalyticTangent Y (0,x)) (AY' : ∀ x∈S,AnalyticTangent Y' (0,x)) :
    MaterialSameCutJets S (fun z=> -2*targetPair κ (X z) (Y z))
      (fun z=> -2*targetPair κ (X' z) (Y' z)) n := by
  have P := LX.prod LY (fun x hx=>analyticAt_of_material_tangent (AX x hx))
    (fun x hx=>analyticAt_of_material_tangent (AX' x hx))
    (fun x hx=>analyticAt_of_material_tangent (AY x hx))
    (fun x hx=>analyticAt_of_material_tangent (AY' x hx))
  exact P.comp (fun z : Tangent×Tangent=> -2*targetPair κ z.1 z.2)
    (fun x hx=>(analyticAt_of_material_tangent (AX x hx)).prod (analyticAt_of_material_tangent (AY x hx)))
    (fun x hx=>(analyticAt_of_material_tangent (AX' x hx)).prod (analyticAt_of_material_tangent (AY' x hx)))
    (fun _ _=>target_pair_normal_read_analytic κ _)

theorem original_actual_B_lower_cut_jets {S : Set W} (OS : IsOpen S) (n : ℕ)
    (F G : TX W→Laboratory) (U Ui V Vi : TX W→M3) (a b : MaterialCutDir W)
    (f : ∀ i,MaterialSameCutJets S (fun q=>F q i) (fun q=>G q i)
      ((n+a.timeCost)+b.timeCost))
    (u : MaterialSameCutJets S U V ((n+a.timeCost)+b.timeCost))
    (iu : MaterialSameCutJets S Ui Vi ((n+a.timeCost)+b.timeCost))
    (AF : ∀ x∈S,AnalyticFieldAt F U Ui (0,x))
    (AG : ∀ x∈S,AnalyticFieldAt G V Vi (0,x)) :
    MaterialSameCutJets S (secondForm F U Ui a.coord b.coord)
      (secondForm G V Vi a.coord b.coord) n := by
  apply material_tangent_cut_jet_assemble
  · intro i
    exact original_actual_spatial_lab_B_lower_cut_jets OS n F G U Ui V Vi a b i (f i)
      (fun x hx=>(AF x hx).lab i) (fun x hx=>(AG x hx).lab i)
  · exact original_actual_compact_B_lower_cut_jets OS n F G U Ui V Vi a b u iu
      (fun x hx=>(AF x hx).compact) (fun x hx=>(AF x hx).inverse)
      (fun x hx=>(AG x hx).compact) (fun x hx=>(AG x hx).inverse)
  · exact fun x hx=>secondForm_analytic (AF x hx).lab (AF x hx).compact (AF x hx).inverse a.coord b.coord
  · exact fun x hx=>secondForm_analytic (AG x hx).lab (AG x hx).compact (AG x hx).inverse a.coord b.coord

theorem original_actual_cut_partial_agreement {S : Set W} (OS : IsOpen S)
    {f g : TX W→ℝ} (a : MaterialCutDir W)
    (aF : ∀ x∈S,AnalyticAt ℝ f (0,x)) (aG : ∀ x∈S,AnalyticAt ℝ g (0,x))
    (low : MaterialSameCutJets S f g a.timeCost) {x : W} (hx : x∈S) :
    scalarPartial f a.coord (0,x)=scalarPartial g a.coord (0,x) :=
  (MaterialSameCutJets.physicalPartial (n:=0) OS a (by simpa only [Nat.zero_add] using low) aF aG) 0 le_rfl x hx

theorem original_actual_cut_second_partial_agreement {S : Set W} (OS : IsOpen S)
    {f g : TX W→ℝ} (a b : MaterialCutDir W)
    (aF : ∀ x∈S,AnalyticAt ℝ f (0,x)) (aG : ∀ x∈S,AnalyticAt ℝ g (0,x))
    (low : MaterialSameCutJets S f g (a.timeCost+b.timeCost)) {x : W} (hx : x∈S) :
    materialD₂ f a.coord b.coord (0,x)=materialD₂ g a.coord b.coord (0,x) := by
  have E := low.physicalPartial OS b aF aG
  let l : ((TX W)→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ b.coord
  exact original_actual_cut_partial_agreement OS a
    (fun y hy=>(l.analyticAt _).comp (aF y hy).fderiv)
    (fun y hy=>(l.analyticAt _).comp (aG y hy).fderiv) E hx

#print axioms original_actual_pairing_lower_cut_jets
#print axioms original_actual_B_lower_cut_jets
#print axioms original_actual_cut_partial_agreement
#print axioms original_actual_cut_second_partial_agreement
end
end SAQG.Sections.Gravity.MaterialGramConnection
