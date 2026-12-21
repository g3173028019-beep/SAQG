import Causal.ActualHeightRegistration

/-! Genuine open neighborhood of the three compatible actual heights,
including all 24 exterior hinge branch margins at each of the three
actual spans. This does not interchange the stationary and width limits. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 420000

abbrev HeightTriple := ℝ×ℝ×ℝ

def actualStrictLengthBranch : Set NorthLengthVariation :=
  {d | ClosedBranchAt d∧ExteriorBranchAt d}

theorem actual_strict_length_branch_isOpen : IsOpen actualStrictLengthBranch := by
  apply isOpen_iff_mem_nhds.2
  intro d hd
  obtain ⟨S,ho,h0,hS⟩ := actual_branches_common_open_at d hd.1 hd.2
  exact Filter.mem_of_superset (ho.mem_nhds h0) hS

private def firstHeight (q : HeightTriple) : NorthLengthVariation := heightRegistration q.1 q.2.1
private def secondHeight (q : HeightTriple) : NorthLengthVariation := heightRegistration q.2.1 q.2.2
private def directHeight (q : HeightTriple) : NorthLengthVariation := heightRegistration q.1 q.2.2

private theorem firstHeight_coord_continuous : Continuous (fun q : HeightTriple => q.1) :=
  continuous_fst

private theorem middleHeight_coord_continuous : Continuous (fun q : HeightTriple => q.2.1) :=
  (continuous_snd : Continuous (@Prod.snd ℝ (ℝ×ℝ))).fst

private theorem lastHeight_coord_continuous : Continuous (fun q : HeightTriple => q.2.2) :=
  (continuous_snd : Continuous (@Prod.snd ℝ (ℝ×ℝ))).snd

private theorem heightRegistration_continuous_comp (a b : HeightTriple→ℝ)
    (A : Continuous a) (B : Continuous b) : Continuous (fun q => heightRegistration (a q) (b q)) := by
  let F (p : ℝ×ℝ) : NorthLengthVariation := heightRegistration p.1 p.2
  let G (q : HeightTriple) : ℝ×ℝ := (a q,b q)
  have HF : Continuous F := actual_height_registration_continuous
  have HG : Continuous G := A.prodMk B
  change Continuous (F ∘ G)
  exact HF.comp HG

private theorem firstHeight_continuous : Continuous firstHeight :=
  heightRegistration_continuous_comp _ _ firstHeight_coord_continuous middleHeight_coord_continuous

private theorem secondHeight_continuous : Continuous secondHeight :=
  heightRegistration_continuous_comp _ _ middleHeight_coord_continuous lastHeight_coord_continuous

private theorem directHeight_continuous : Continuous directHeight :=
  heightRegistration_continuous_comp _ _ firstHeight_coord_continuous lastHeight_coord_continuous

def trueHeightOrder : Set HeightTriple := {q | 0<q.1∧q.1<q.2.1∧q.2.1<q.2.2}

theorem true_height_order_isOpen : IsOpen trueHeightOrder := by
  exact (isOpen_lt (continuous_const : Continuous (fun _ : HeightTriple => (0:ℝ))) firstHeight_coord_continuous).inter
    ((isOpen_lt firstHeight_coord_continuous middleHeight_coord_continuous).inter
      (isOpen_lt middleHeight_coord_continuous lastHeight_coord_continuous))

def nearbyActualCutTriple : Set HeightTriple :=
  trueHeightOrder ∩ (firstHeight ⁻¹' actualStrictLengthBranch ∩
    (secondHeight ⁻¹' actualStrictLengthBranch ∩ directHeight ⁻¹' actualStrictLengthBranch))

theorem nearby_actual_cut_triple_isOpen : IsOpen nearbyActualCutTriple :=
  true_height_order_isOpen.inter ((actual_strict_length_branch_isOpen.preimage firstHeight_continuous).inter
    ((actual_strict_length_branch_isOpen.preimage secondHeight_continuous).inter
      (actual_strict_length_branch_isOpen.preimage directHeight_continuous)))

private theorem actual_concrete_span_is_strict (s : ActualChronologicalSpan) :
    chronReference s∈actualStrictLengthBranch :=
  ⟨actual_chronological_closed_branch s,actual_chronological_exterior_branch s⟩

private theorem actual_center_first_reads : firstHeight ((1,2,3):HeightTriple)=chronReference .first := by
  simpa [firstHeight,chronOld,chronNew] using actual_height_registration_reads_concrete .first

private theorem actual_center_second_reads : secondHeight ((1,2,3):HeightTriple)=chronReference .second := by
  simpa [secondHeight,chronOld,chronNew] using actual_height_registration_reads_concrete .second

private theorem actual_center_direct_reads : directHeight ((1,2,3):HeightTriple)=chronReference .direct := by
  simpa [directHeight,chronOld,chronNew] using actual_height_registration_reads_concrete .direct

theorem actual_center_triple_is_strict : ((1,2,3):HeightTriple)∈nearbyActualCutTriple := by
  refine ⟨?_,?_,?_,?_⟩
  · change (0:ℝ)<1∧(1:ℝ)<2∧(2:ℝ)<3
    norm_num
  · change firstHeight ((1,2,3):HeightTriple)∈actualStrictLengthBranch
    rw [actual_center_first_reads]
    exact actual_concrete_span_is_strict .first
  · change secondHeight ((1,2,3):HeightTriple)∈actualStrictLengthBranch
    rw [actual_center_second_reads]
    exact actual_concrete_span_is_strict .second
  · change directHeight ((1,2,3):HeightTriple)∈actualStrictLengthBranch
    rw [actual_center_direct_reads]
    exact actual_concrete_span_is_strict .direct

theorem actual_nearby_cut_strict_window : ∃ r : ℝ, 0<r ∧
    Metric.ball ((1,2,3):HeightTriple) r ⊆ nearbyActualCutTriple :=
  Metric.isOpen_iff.1 nearby_actual_cut_triple_isOpen _ actual_center_triple_is_strict

#print axioms actual_height_registration_reads_concrete
#print axioms actual_inserted_height_leg_table
#print axioms actual_nearby_cut_strict_window
end
end SAQG.Causal.FacetTransport
