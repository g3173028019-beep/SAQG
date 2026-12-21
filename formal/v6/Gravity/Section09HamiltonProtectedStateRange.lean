import Gravity.Section09HamiltonActualJetRanges

/-! One compact jet range for each native chart on one state
neighborhood. The prepared request never enters the compact state
range. A smaller closed native ball keeps the state-only cutoff in the
larger chart, before any periodization. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Metric
open scoped ContDiff Topology
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection

variable {I B A E : Type*} [Fintype I] [TopologicalSpace B]
  [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem original_projected_packed_state_compact_guard
    (S : RealTorusCinf I A) (state : B→A) (sC : Continuous state)
    (n : ℕ) (project : CorrectionJet (I→ℝ) n→L[ℝ]E)
    (center : TorusCover) (radius outer : ℝ) (margin : radius<outer)
    (O : Set (E×TorusCover)) (oO : IsOpen O) (ref : B)
    (U₀ : Set B) (o₀ : IsOpen U₀) (b₀ : ref∈U₀)
    (refRegular : ∀ q∈closedBall center radius,
      (project (actualCorrectionDirectionalJet coverAxis n (S.read (state ref)) q),q)∈O) :
    ∃ (U : Set B) (K : Set (E×TorusCover)),
      IsOpen U ∧ ref∈U ∧ U⊆U₀ ∧ IsCompact K ∧
      K⊆O ∩ Prod.snd ⁻¹' ball center outer ∧
      ∀ b∈U, ∀ q∈closedBall center radius,
        (project (actualCorrectionDirectionalJet coverAxis n (S.read (state b)) q),q)∈K := by
  let C := closedBall center radius
  have Cc : IsCompact C := isCompact_closedBall _ _
  let : CompactSpace C := isCompact_iff_compactSpace.mp Cc
  let h : B×C→E×TorusCover := fun z=>
    (project (actualCorrectionDirectionalJet coverAxis n (S.read (state z.1)) z.2.1),z.2.1)
  have hC : Continuous h :=
    (project.continuous.comp ((S.continuous_directional_joint_on_compact C Cc coverAxis n).comp
      ((sC.comp continuous_fst).prodMk continuous_snd))).prodMk
      (continuous_subtypeVal.comp continuous_snd)
  let f : C→E×TorusCover := fun q=>h (ref,q)
  have fc : Continuous f := hC.comp (continuous_const.prodMk continuous_id)
  let V : Set (E×TorusCover) := O ∩ Prod.snd ⁻¹' ball center outer
  have vO : IsOpen V := oO.inter (isOpen_ball.preimage continuous_snd)
  have on : range f⊆V := by
    rintro _ ⟨q,rfl⟩
    have hit : (project (actualCorrectionDirectionalJet coverAxis n (S.read (state ref)) q.1),q.1)∈O :=
      refRegular q.1 q.2
    have qb : q.1∈ball center outer := mem_ball.mpr ((mem_closedBall.mp q.2).trans_lt margin)
    change (project (actualCorrectionDirectionalJet coverAxis n (S.read (state ref)) q.1),q.1)∈V
    exact ⟨hit,qb⟩
  let : ProperSpace (E×TorusCover) := FiniteDimensional.proper_real _
  let : LocallyCompactSpace (E×TorusCover) := locallyCompact_of_proper
  obtain ⟨K,kC,first,last⟩ := exists_compact_between (isCompact_range fc) vO on
  have o : IsOpen (h ⁻¹' interior K) := isOpen_interior.preimage hC
  have refIn : ({ref}:Set B) ×ˢ (univ : Set C) ⊆ h ⁻¹' interior K := by
    rintro ⟨y,q⟩ ⟨hy,_⟩
    have eq : y=ref := hy
    subst y
    exact first ⟨q,rfl⟩
  obtain ⟨D,W,oD,_,d,w,all⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ o refIn
  refine ⟨D∩U₀,K,oD.inter o₀,⟨d rfl,b₀⟩,inter_subset_right,kC,last,?_⟩
  intro a ha q hq
  have e : (a,(⟨q,hq⟩ : C))∈h ⁻¹' interior K := all ⟨ha.1,w (mem_univ _)⟩
  exact interior_subset e

/-- All active charts use the very same open state neighborhood. -/
theorem original_projected_packed_all_states_common_compact_guards
    {J : Type*} [Fintype J]
    (S : RealTorusCinf I A) (state : B→A) (sC : Continuous state)
    (n : ℕ) (project : J→CorrectionJet (I→ℝ) n→L[ℝ]E)
    (center : J→TorusCover) (radius outer : J→ℝ) (margin : ∀ i,radius i<outer i)
    (O : J→Set (E×TorusCover)) (oO : ∀ i,IsOpen (O i)) (ref : B)
    (U₀ : Set B) (o₀ : IsOpen U₀) (b₀ : ref∈U₀)
    (refRegular : ∀ i,∀ q∈closedBall (center i) (radius i),
      (project i (actualCorrectionDirectionalJet coverAxis n (S.read (state ref)) q),q)∈O i) :
    ∃ (U : Set B) (K : J→Set (E×TorusCover)),
      IsOpen U ∧ ref∈U ∧ U⊆U₀ ∧
      (∀ i,IsCompact (K i) ∧ K i⊆O i ∩ Prod.snd ⁻¹' ball (center i) (outer i)) ∧
      ∀ b∈U, ∀ i, ∀ q∈closedBall (center i) (radius i),
        (project i (actualCorrectionDirectionalJet coverAxis n (S.read (state b)) q),q)∈K i := by
  have all (i : J) := original_projected_packed_state_compact_guard S state sC n
    (project i) (center i) (radius i) (outer i) (margin i) (O i) (oO i) ref U₀ o₀ b₀
    (refRegular i)
  choose V K vo rv v0 kc ki hits using all
  have oV : IsOpen (⋂ i,V i) := isOpen_iInter_of_finite vo
  refine ⟨U₀∩⋂ i,V i,K,o₀.inter oV,⟨b₀,mem_iInter.mpr rv⟩,inter_subset_left,
    fun i=>⟨kc i,ki i⟩,?_⟩
  intro b hb i q hq
  exact hits i b ((mem_iInter.mp hb.2) i) q hq

#print axioms original_projected_packed_all_states_common_compact_guards
#print axioms original_projected_packed_state_compact_guard
end SAQG.Sections.Gravity.Hamilton09
