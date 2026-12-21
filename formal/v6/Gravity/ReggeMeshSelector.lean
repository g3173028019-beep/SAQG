import Gravity.AffineMeshBoundary

/-! Actual finite mesh point selection, including on shared boundaries.
Select the least index among containing physical simplices. Fibers
are measurable, and the choice agrees almost everywhere with the
assigned piecewise-affine geometry on each actual cell. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar
open scoped BigOperators ContDiff Topology Function
noncomputable section
set_option maxHeartbeats 500000

variable {Q X : Type} [Fintype Q]

def regionIndices (S : Q → Set X) (x : X) : Finset (Fin (Fintype.card Q)) := by
  classical
  exact Finset.univ.filter (fun i => x∈S ((Fintype.equivFin Q).symm i))

theorem regionIndices_mem (S : Q → Set X) (x : X) (i : Fin (Fintype.card Q)) :
    i∈regionIndices S x ↔ x∈S ((Fintype.equivFin Q).symm i) := by
  classical
  simp [regionIndices]

theorem regionIndices_nonempty (S : Q → Set X) (x : X) :
    (regionIndices S x).Nonempty ↔ ∃ q, x∈S q := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,(regionIndices_mem S x i).mp hi⟩
  · rintro ⟨q,hq⟩
    exact ⟨Fintype.equivFin Q q,(regionIndices_mem S x _).mpr (by simpa using hq)⟩

def firstRegion (fallback : Q) (S : Q → Set X) (x : X) : Q := by
  classical
  exact if h : (regionIndices S x).Nonempty then
    (Fintype.equivFin Q).symm ((regionIndices S x).min' h) else fallback

theorem firstRegion_contains (fallback : Q) (S : Q → Set X) {x : X}
    (h : ∃ q, x∈S q) : x∈S (firstRegion fallback S x) := by
  classical
  have hn := (regionIndices_nonempty S x).mpr h
  rw [firstRegion,dif_pos hn]
  exact (regionIndices_mem S x _).mp (Finset.min'_mem _ _)

theorem firstRegion_priority (fallback : Q) (S : Q → Set X) {x : X} {q : Q}
    (h : x∈S q) : Fintype.equivFin Q (firstRegion fallback S x)≤Fintype.equivFin Q q := by
  classical
  have hn := (regionIndices_nonempty S x).mpr ⟨q,h⟩
  rw [firstRegion,dif_pos hn,Equiv.apply_symm_apply]
  exact Finset.min'_le _ _ ((regionIndices_mem S x _).mpr (by simpa using h))

theorem firstRegion_eq_iff (fallback : Q) (S : Q → Set X) (x : X) (q : Q) :
    firstRegion fallback S x=q ↔
      (x∈S q ∧ ∀ r : Q, Fintype.equivFin Q r<Fintype.equivFin Q q → x∉S r) ∨
        ((∀ r : Q, x∉S r) ∧ fallback=q) := by
  classical
  by_cases h : ∃ q, x∈S q
  · constructor
    · intro he
      left
      refine ⟨he ▸ firstRegion_contains fallback S h,?_⟩
      intro r hr hmr
      have hp := firstRegion_priority fallback S hmr
      rw [he] at hp
      exact (not_lt_of_ge hp) hr
    · rintro (⟨hs,hh⟩|⟨hh,_⟩)
      · apply (Fintype.equivFin Q).injective
        apply le_antisymm (firstRegion_priority fallback S hs)
        exact le_of_not_gt (fun hl => hh _ hl (firstRegion_contains fallback S h))
      · obtain ⟨r,hr⟩ := h
        exact (hh r hr).elim
  · have hn : ¬(regionIndices S x).Nonempty := mt (regionIndices_nonempty S x).mp h
    rw [firstRegion,dif_neg hn]
    have H (r : Q) : x∉S r := fun hr => h ⟨r,hr⟩
    simp [H]

theorem measurable_firstRegion_comp [MeasurableSpace X] {Y : Type} [MeasurableSpace Y]
    (fallback : Q) (S : Q → Set X) (hS : ∀ q, MeasurableSet (S q)) (f : Q → Y) :
    Measurable (fun x => f (firstRegion fallback S x)) := by
  classical
  letI : MeasurableSpace Q := ⊤
  have hf : Measurable f := measurable_from_top
  apply hf.comp
  apply measurable_to_countable'
  intro q
  let A : Set X := S q \ ⋃ r : {r : Q // Fintype.equivFin Q r<Fintype.equivFin Q q}, S r.1
  let B : Set X := if fallback=q then (⋃ r : Q, S r)ᶜ else ∅
  have he : (firstRegion fallback S) ⁻¹' {q}=A∪B := by
    ext x
    have hA : x∈A ↔
        (x∈S q ∧ ∀ r : Q, Fintype.equivFin Q r<Fintype.equivFin Q q → x∉S r) := by
      constructor
      · intro hx
        refine ⟨hx.1,?_⟩
        intro r hr hxr
        exact hx.2 (mem_iUnion.mpr ⟨⟨r,hr⟩,hxr⟩)
      · rintro ⟨hx,hnot⟩
        refine ⟨hx,?_⟩
        intro h
        obtain ⟨r,hr⟩ := mem_iUnion.mp h
        exact hnot r.1 r.2 hr
    have hB : x∈B ↔ (∀ r : Q, x∉S r) ∧ fallback=q := by
      by_cases hq : fallback=q <;> simp [B,hq]
    rw [mem_preimage,mem_singleton_iff,firstRegion_eq_iff,mem_union,hA,hB]
  rw [he]
  have hA : MeasurableSet A := (hS q).diff
    (MeasurableSet.iUnion fun r : {r : Q // Fintype.equivFin Q r<Fintype.equivFin Q q} => hS r.1)
  refine hA.union ?_
  unfold B
  split
  · exact (MeasurableSet.iUnion hS).compl
  · exact MeasurableSet.empty

def selectPhysicalCell (fallback : Q) (S : Q → AffineCell) (x : Coord) : AffineCell :=
  S (firstRegion fallback (fun q => (S q).physicalSimplex) x)

theorem selectPhysicalCell_contains (fallback : Q) (S : Q → AffineCell) (x : Coord)
    (hx : x∈⋃ q, (S q).physicalSimplex) :
    x∈(selectPhysicalCell fallback S x).physicalSimplex :=
  firstRegion_contains fallback _ (mem_iUnion.mp hx)

theorem measurable_selectPhysicalInterpolation (fallback : Q) (S : Q → AffineCell)
    (p : Coord → EdgeMetric Coord) (u v : Coord) :
    Measurable (fun x => interpolant (selectPhysicalCell fallback S x) p u v) :=
  measurable_firstRegion_comp fallback _ (fun q => (S q).physicalSimplex_compact.measurableSet)
    (fun q => interpolant (S q) p u v)

theorem ae_only_physicalCell (S : Q → AffineCell)
    (hd : Pairwise (Disjoint on fun q => interior (S q).physicalSimplex)) (q : Q) :
    ∀ᵐ x ∂volume.restrict (S q).physicalSimplex,
      ∀ r : Q, x∈(S r).physicalSimplex → r=q := by
  classical
  apply ae_all_iff.mpr
  intro r
  by_cases h : r=q
  · exact Filter.Eventually.of_forall fun _ _ => h
  · have hNull := affineCells_AEDisjoint (S q) (S r) (hd (Ne.symm h))
    have hr : volume.restrict (S q).physicalSimplex (S r).physicalSimplex=0 := by
      rw [Measure.restrict_apply (S r).physicalSimplex_compact.measurableSet,inter_comm]
      exact hNull
    have he : ∀ᵐ x ∂volume.restrict (S q).physicalSimplex, x∉(S r).physicalSimplex := by
      rw [ae_iff]
      simpa only [not_not,Set.setOf_mem_eq] using hr
    exact he.mono fun x hx hxr => (hx hxr).elim

theorem selectPhysicalCell_ae (fallback : Q) (S : Q → AffineCell)
    (hd : Pairwise (Disjoint on fun q => interior (S q).physicalSimplex)) (q : Q) :
    (fun x => selectPhysicalCell fallback S x)=ᵐ[volume.restrict (S q).physicalSimplex] (fun _ => S q) := by
  filter_upwards [ae_only_physicalCell S hd q,ae_restrict_mem (S q).physicalSimplex_compact.measurableSet] with x hxs hq
  unfold selectPhysicalCell
  congr 1
  exact hxs _ (firstRegion_contains fallback (fun r : Q => (S r).physicalSimplex) (x:=x) ⟨q,hq⟩)

end
end SAQG.Sections.Gravity.ReggeInterpolation
