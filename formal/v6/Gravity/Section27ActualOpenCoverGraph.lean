import Gravity.Section27FiniteCoverDirichlet
import Gravity.Section27QuietAreaSupport
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Topological and measure instantiation for the actual §27 screen:
each sheet of the genuine doubled rectangle is connected, the two
sheets meet on the original seam, and a finite nonempty open cover
with the genuine full-support quiet area has uniformly positive
overlaps on all edges and bounded graph paths. Covers with verified
local energy estimates need still be supplied; no elliptic existence
or choice of test-space completion is deduced here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Set MeasureTheory Filter Topology
namespace SAQG.Full.Gravity.ProductScreen.CoverPoincare

/-- Direct quotient proof of connectedness: do not assume an orientation
or appeal to unspecified connectedness of an ambient sphere model. -/
theorem actual_four_core_screen_connected : ConnectedSpace FourCoreScreen := by
  let _ : ConnectedSpace (Icc (-(8:ℝ)) 8) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num))
  let q := fun (s : Bool) (p : Rect 8 8)=> (Quotient.mk (rectangleSeam 8 8) (s,p) : FourCoreScreen)
  have qc (s : Bool) : Continuous (q s) :=
    (continuous_quotient_mk' : Continuous
      (fun p : Bool×Rect 8 8=>(Quotient.mk (rectangleSeam 8 8) p : FourCoreScreen))).comp
      (continuous_const.prodMk continuous_id)
  have join : (range (q false) ∩ range (q true)).Nonempty := by
    let p : Rect 8 8 := (⟨8,by norm_num⟩,⟨8,by norm_num⟩)
    refine ⟨q false p,⟨⟨p,rfl⟩,p,?_⟩⟩
    apply Quotient.sound
    change p=p ∧ (true=false ∨ rectRadius 8 8 p=1)
    exact ⟨rfl,Or.inr (by norm_num [p,rectRadius,boxRadius])⟩
  have all : range (q false) ∪ range (q true)=(univ : Set FourCoreScreen) := by
    apply eq_univ_of_forall
    intro x
    refine Quotient.inductionOn x ?_
    rintro ⟨s,p⟩
    cases s
    · exact Or.inl ⟨p,rfl⟩
    · exact Or.inr ⟨p,rfl⟩
  apply connectedSpace_iff_univ.mpr
  rw [←all]
  exact IsConnected.union join (isConnected_range (qc false)) (isConnected_range (qc true))

def positiveOpenCoverGraph {X ι : Type*} (U : ι→Set X) : SimpleGraph ι where
  Adj i j := i≠j ∧ (U i∩U j).Nonempty
  symm := ⟨by
    intro i j h
    exact ⟨h.1.symm,by simpa only [inter_comm] using h.2⟩⟩
  loopless := ⟨by intro i h; exact h.1 rfl⟩

theorem actual_open_cover_overlap_reachable {X ι : Type*}
    [TopologicalSpace X] [PreconnectedSpace X]
    (U : ι→Set X) (hU : ∀ i,IsOpen (U i)) (nonempty : ∀ i,(U i).Nonempty)
    (cover : ∀ x,∃ i,x∈U i) (i j : ι) :
    (positiveOpenCoverGraph U).Reachable i j := by
  classical
  let G := positiveOpenCoverGraph U
  let L := ⋃ k, ⋃ _ : G.Reachable i k, U k
  let R := ⋃ k, ⋃ _ : ¬G.Reachable i k, U k
  have hL : IsOpen L := isOpen_iUnion fun k=>isOpen_iUnion fun _=>hU k
  have hR : IsOpen R := isOpen_iUnion fun k=>isOpen_iUnion fun _=>hU k
  have covers : (univ : Set X)⊆L∪R := by
    intro x _
    obtain ⟨k,hk⟩ := cover x
    by_cases H : G.Reachable i k
    · exact Or.inl (mem_iUnion.2 ⟨k,mem_iUnion.2 ⟨H,hk⟩⟩)
    · exact Or.inr (mem_iUnion.2 ⟨k,mem_iUnion.2 ⟨H,hk⟩⟩)
  have disj : ∀ x, x∈L → x∈R → False := by
    intro x hx hy
    obtain ⟨k,HK⟩ := mem_iUnion.1 hx
    obtain ⟨l,HL⟩ := mem_iUnion.1 hy
    obtain ⟨hk,xk⟩ := mem_iUnion.1 HK
    obtain ⟨hl,xl⟩ := mem_iUnion.1 HL
    by_cases eql : k=l
    · exact hl (eql ▸ hk)
    · have E : G.Adj k l := ⟨eql,⟨x,xk,xl⟩⟩
      exact hl (hk.trans E.reachable)
  have empty : (univ : Set X) ∩ (L∩R)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    exact fun x hx=>disj x hx.2.1 hx.2.2
  have sel := isPreconnected_iff_subset_of_disjoint.1
    (isPreconnected_univ : IsPreconnected (univ : Set X)) L R hL hR covers empty
  by_contra hn
  obtain ⟨x,hx⟩ := nonempty i
  obtain ⟨y,hy⟩ := nonempty j
  have left : x∈L := mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨SimpleGraph.Reachable.refl (G:=G) i,hx⟩⟩
  have right : y∈R := mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨hn,hy⟩⟩
  rcases sel with A|B
  · exact disj y (A (mem_univ _)) right
  · exact disj x left (B (mem_univ _))

/-- Connected overlap paths have at most card patches steps; the
positive common edge lower bound is the minimum across the actually
nonempty overlaps (with a harmless positive placeholder for nonedges). -/
theorem actual_finite_open_cover_overlap_paths {X ι : Type*}
    [TopologicalSpace X] [PreconnectedSpace X] [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    (U : ι→Set X) (hU : ∀ i,IsOpen (U i)) (nonempty : ∀ i,(U i).Nonempty)
    (cover : ∀ x,∃ i,x∈U i) (anchor : ι) :
    ∃ δ>0,∀ i,∃ n≤Fintype.card ι,∃ p : ℕ→ι,p 0=anchor ∧ p n=i ∧
      ∀ k<n,δ≤μ.real (U (p (k+1))∩U (p k)) := by
  classical
  let e := fun p : ι×ι=>if (U p.1∩U p.2).Nonempty then μ.real (U p.1∩U p.2) else 1
  let E := Finset.univ.image e
  have all (p : ι×ι) : 0<e p := by
    by_cases T : (U p.1∩U p.2).Nonempty
    · have P := IsOpen.measure_pos μ ((hU p.1).inter (hU p.2)) T
      change 0<(if (U p.1∩U p.2).Nonempty then μ.real (U p.1∩U p.2) else 1)
      rw [ite_eq_left T]
      exact ENNReal.toReal_pos P.ne' (measure_ne_top _ _)
    · change 0<(if (U p.1∩U p.2).Nonempty then μ.real (U p.1∩U p.2) else 1)
      rw [ite_eq_right T]
      norm_num
  have mem (p : ι×ι) : e p∈E := Finset.mem_image.2 ⟨p,Finset.mem_univ _,rfl⟩
  have En : E.Nonempty := ⟨e (anchor,anchor),mem _⟩
  let δ := E.min' En
  have δpos : 0<δ := by
    obtain ⟨p,_,Hp⟩ := Finset.mem_image.1 (Finset.min'_mem E En)
    change 0<E.min' En
    rw [←Hp]
    exact all p
  refine ⟨δ,δpos,fun i=>?_⟩
  have R := actual_open_cover_overlap_reachable U hU nonempty cover anchor i
  apply R.elim_path
  intro q
  let w : (positiveOpenCoverGraph U).Walk anchor i := q
  have leCard : w.length≤Fintype.card ι := q.property.length_lt.le
  refine ⟨w.length,leCard,w.getVert,w.getVert_zero,w.getVert_length,?_⟩
  intro k K
  have B := (w.adj_getVert_succ K).symm
  have T : (U (w.getVert (k+1))∩U (w.getVert k)).Nonempty := B.2
  have M := Finset.min'_le E (e (w.getVert (k+1),w.getVert k)) (mem _)
  change δ≤(if (U (w.getVert (k+1))∩U (w.getVert k)).Nonempty
    then μ.real (U (w.getVert (k+1))∩U (w.getVert k)) else 1) at M
  rwa [ite_eq_left T] at M

local instance : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance : BorelSpace FourCoreScreen := ⟨rfl⟩

theorem actual_four_core_finite_open_cover_overlap_paths {ι : Type*} [Fintype ι]
    (U : ι→Set FourCoreScreen) (hU : ∀ i,IsOpen (U i)) (nonempty : ∀ i,(U i).Nonempty)
    (cover : ∀ x,∃ i,x∈U i) (anchor : ι) :
    ∃ δ>0,∀ i,∃ n≤Fintype.card ι,∃ p : ℕ→ι,p 0=anchor ∧ p n=i ∧
      ∀ k<n,δ≤actualFourCoreQuietArea.real (U (p (k+1))∩U (p k)) := by
  let _ := actual_four_core_screen_connected
  exact actual_finite_open_cover_overlap_paths actualFourCoreQuietArea U hU nonempty cover anchor

/-- Finite actual screen Poincaré: the topological path and overlap
measure premises are no longer supplied by the caller. The
remaining local energy estimates must be on the chosen open cover. -/
theorem actual_four_core_open_cover_global_dirichlet {ι : Type*} [Fintype ι]
    (U : ι→Set FourCoreScreen) (hU : ∀ i,IsOpen (U i)) (nonempty : ∀ i,(U i).Nonempty)
    (cover : ∀ x,∃ i,x∈U i) (anchor : ι)
    (f energy : FourCoreScreen→ℝ) (c : ι→ℝ) (C : ℝ) (hC : 0≤C)
    (hf : Integrable f actualFourCoreQuietArea)
    (hf₂ : Integrable (fun x=>(f x)^2) actualFourCoreQuietArea)
    (he : Integrable energy actualFourCoreQuietArea) (ne : ∀ᵐ x ∂actualFourCoreQuietArea,0≤energy x)
    (loc : ∀ i,varianceAbout actualFourCoreQuietArea (U i) f (c i)≤
      C*(∫ x in U i,energy x ∂actualFourCoreQuietArea)) :
    ∃ δ>0,varianceAbout actualFourCoreQuietArea univ f (globalPhysicalMean actualFourCoreQuietArea f)≤
      (2+8*(Fintype.card ι:ℝ)^2*(∑ i,actualFourCoreQuietArea.real (U i))/δ)*
        ((Fintype.card ι:ℝ)*C)*(∫ x,energy x ∂actualFourCoreQuietArea) := by
  obtain ⟨δ,hd,paths⟩ := actual_four_core_finite_open_cover_overlap_paths U hU nonempty cover anchor
  have μp : 0<actualFourCoreQuietArea.real univ := by
    have n : (univ : Set FourCoreScreen).Nonempty := (nonempty anchor).mono (subset_univ _)
    have H := actual_four_core_quiet_area_open_positive isOpen_univ n
    exact ENNReal.toReal_pos H.ne' (measure_ne_top _ _)
  exact ⟨δ,hd,actual_finite_connected_cover_global_dirichlet actualFourCoreQuietArea μp f energy
    hf hf₂ he ne U (fun i=>(hU i).measurableSet) (ae_of_all _ cover) c anchor
    (Fintype.card ι) δ C hd hC paths loc⟩

#print axioms actual_four_core_screen_connected
#print axioms actual_open_cover_overlap_reachable
#print axioms actual_finite_open_cover_overlap_paths
#print axioms actual_four_core_finite_open_cover_overlap_paths
#print axioms actual_four_core_open_cover_global_dirichlet
end SAQG.Full.Gravity.ProductScreen.CoverPoincare
