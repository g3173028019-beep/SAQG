import Gravity.Section09MovingC4Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! For ordinary tame superposition one may keep the same single direct
base neighborhood, shrunk to a compact range inside each literal jet guard. -/
noncomputable section
open Set
open scoped Topology ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site

variable {H B A : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace B] [Fintype A]

theorem original_actual_moving_compact_jet_range
    (L : B → A → Site H) (ref : B)
    (O K : A→Set H) (hO : ∀ i,IsOpen (O i))
    (kc : ∀ i,IsCompact (K i)) (ki : ∀ i,K i⊆O i)
    (X : ∀ b i,ContDiffOn ℝ ∞ (L b i).X (O i))
    (R : ∀ b i,ContDiffOn ℝ ∞ (L b i).R (O i))
    (cjet : ∀ i,Continuous (fun b=>(L b i).physicalFourthJetOn (ki i) (hO i) (X b i) (R b i)))
    (G : A→Set ProfileJet4) (gOpen : ∀ i,IsOpen (G i))
    (refJet : ∀ i,MapsTo (L ref i).physicalFourthJet (K i) (G i))
    {U : Set B} (uOpen : IsOpen U) (inU : ref∈U) :
    ∃ W : Set B, ∃ J : A→Set ProfileJet4,
      IsOpen W ∧ ref∈W ∧ W⊆U ∧ (∀ i,IsCompact (J i) ∧ J i⊆G i) ∧
        ∀ b∈W,∀ i,MapsTo (L b i).physicalFourthJet (K i) (J i) := by
  let : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
  let : FiniteDimensional ℝ (Matrix (Fin 3) (Fin 3) ℂ) := by
    change FiniteDimensional ℝ (Fin 3 → Fin 3 → ℂ)
    infer_instance
  let : ProperSpace (Matrix (Fin 3) (Fin 3) ℂ) := FiniteDimensional.proper_real _
  let : LocallyCompactSpace (Matrix (Fin 3) (Fin 3) ℂ) := locallyCompact_of_proper
  let : LocallyCompactSpace CorrectionProfileBase := by
    unfold CorrectionProfileBase CorrectionBackgroundProfile Tangent Laboratory
      SAQG.Sections.Gravity.QuietAnalyticChart.MovingInput
      SAQG.Sections.Gravity.QuietAnalyticChart.Spacetime
      SAQG.Sections.Gravity.QuietAnalyticChart.FieldOffsets
    infer_instance
  let : LocallyCompactSpace ProfileJet4 := by
    change LocallyCompactSpace ((Fin 4→Fin 5)→CorrectionProfileBase)
    exact Pi.locallyCompactSpace_of_finite
  let Θ (i : A) := fun b=>(L b i).physicalFourthJetOn (ki i) (hO i) (X b i) (R b i)
  have ex (i : A) : ∃ J,IsCompact J ∧ ((L ref i).physicalFourthJet '' K i)⊆interior J ∧ J⊆G i := by
    have cp : IsCompact ((L ref i).physicalFourthJet '' K i) :=
      (kc i).image_of_continuousOn
        ((original_actual_directional_jet_smooth (L ref i).d (fun x=>((L ref i).X x,(L ref i).R x))
          4 (hO i) ((X ref i).prodMk (R ref i))).continuousOn.mono (ki i))
    exact exists_compact_between cp (gOpen i) (refJet i).image_subset
  choose J jc jRef jGuard using ex
  let V (i : A) := Θ i ⁻¹' {f | MapsTo f univ (interior (J i))}
  have Vo (i : A) : IsOpen (V i) := by
    let : CompactSpace (K i) := isCompact_iff_compactSpace.mp (kc i)
    exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_interior).preimage (cjet i)
  have refV (i : A) : ref∈V i := fun q _=>jRef i ⟨q,q.2,rfl⟩
  refine ⟨U∩⋂ i,V i,J,uOpen.inter (isOpen_iInter_of_finite Vo),
    ⟨inU,mem_iInter.mpr refV⟩,inter_subset_left,fun i=>⟨jc i,jGuard i⟩,?_⟩
  intro b hb i q hq
  have Q := mem_iInter.mp hb.2 i
  change MapsTo (Θ i b) univ (interior (J i)) at Q
  exact interior_subset (Q (x:=⟨q,hq⟩) (mem_univ _))

#print axioms original_actual_moving_compact_jet_range
end SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site
