import Section09PhysicalPeriodicMask

/-! §9 2827–2836. Finite cover of compact physical data by genuine
regular chart collars, with smooth periodic weights. The denominator
is positive everywhere, even on the exterior. -/
open Set Filter Metric Function Finset
open scoped ContDiff BigOperators Topology
namespace SAQG.Sections.Gravity.Smooth9
namespace RingMask

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

variable {ι : Type*} (O : ι → Set Coord)

structure NativeMaskChart where
  nativeIndex : ι
  center : Coord
  bump : ContDiffBump center
  small : bump.rOut < 1/2
  closed_in_native : closedBall center bump.rOut ⊆ O nativeIndex

def NativeMaskChart.inner (C : NativeMaskChart O) : Set Coord := ball C.center C.bump.rIn

theorem nativeMaskChart_at {x : Coord} {i : ι} (hn : x ∈ O i) (ho : IsOpen (O i)) :
    ∃ C : NativeMaskChart O, C.nativeIndex=i ∧ x ∈ C.inner O := by
  obtain ⟨ε,hε,B⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hn)
  let r := min (ε/2) (1/4)
  have rpos : 0<r := lt_min (by positivity) (by norm_num)
  have rε : r<ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have rhalf : r<1/2 := (min_le_right _ _).trans_lt (by norm_num)
  let b : ContDiffBump x := ⟨r/2,r,by positivity,half_lt_self rpos⟩
  refine ⟨⟨i,x,b,rhalf,?_⟩,rfl,?_⟩
  · exact fun y hy => B (mem_ball.mpr ((mem_closedBall.mp hy).trans_lt rε))
  · exact mem_ball_self (by change 0<r/2; positivity)

structure FiniteNativeMaskAtlas (K : Set Coord) where
  charts : Finset (NativeMaskChart O)
  covers : K ⊆ ⋃ C ∈ charts, C.inner O

theorem finite_native_mask_atlas {K : Set Coord} (cpt : IsCompact K)
    (o : ∀ i, IsOpen (O i)) (cover : K ⊆ ⋃ i, O i) :
    Nonempty (FiniteNativeMaskAtlas O K) := by
  have all : K ⊆ ⋃ C : NativeMaskChart O, C.inner O := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hx)
    obtain ⟨C,_,hc⟩ := nativeMaskChart_at O hi (o i)
    exact mem_iUnion.mpr ⟨C,hc⟩
  obtain ⟨s,hs⟩ := cpt.elim_finite_subcover (fun C : NativeMaskChart O => C.inner O)
    (fun _ => isOpen_ball) all
  exact ⟨⟨s,hs⟩⟩

private theorem bump_zero (C : NativeMaskChart O) (x : Coord)
    (hx : x ∉ closedBall C.center C.bump.rOut) : C.bump x = 0 := by
  by_contra h
  apply hx (ball_subset_closedBall ?_)
  rwa [← C.bump.support_eq]

def NativeMaskChart.periodicBump (C : NativeMaskChart O) (x : Coord) : ℝ :=
  periodize (fun p : ℝ × Coord => C.bump p.2) (0,x)

theorem periodicBump_smooth (C : NativeMaskChart O) : ContDiff ℝ ∞ (C.periodicBump O) := by
  exact (periodize_smooth (fun p : ℝ × Coord => C.bump p.2) C.center C.bump.rOut
    (C.bump.contDiff.comp contDiff_snd) (fun _ y => bump_zero O C y)).comp
    (contDiff_const.prodMk contDiff_id)

theorem periodicBump_periodic (C : NativeMaskChart O) (k : Lattice) (x : Coord) :
    C.periodicBump O (x+latticeVector k)=C.periodicBump O x :=
  periodize_periodic (fun p : ℝ × Coord => C.bump p.2) k 0 x

theorem periodicBump_readback (C : NativeMaskChart O) (x : Coord) (k : Lattice)
    (h : x-latticeVector k ∈ closedBall C.center C.bump.rOut) :
    C.periodicBump O x = C.bump (x-latticeVector k) :=
  periodize_chart_readback (fun p : ℝ × Coord => C.bump p.2) C.small
    (fun _ y => bump_zero O C y) 0 x k h

theorem periodicBump_zero (C : NativeMaskChart O) (x : Coord)
    (h : x ∉ translates C.center C.bump.rOut) : C.periodicBump O x=0 :=
  periodize_zero_exterior (fun p : ℝ × Coord => C.bump p.2) _ _
    (fun _ y => bump_zero O C y) 0 x h

theorem periodicBump_unit_interval (C : NativeMaskChart O) (x : Coord) :
    0≤C.periodicBump O x ∧ C.periodicBump O x≤1 := by
  by_cases h : x ∈ translates C.center C.bump.rOut
  · obtain ⟨k,hk⟩ := h
    rw [periodicBump_readback O C x k hk]
    exact ⟨C.bump.nonneg,C.bump.le_one⟩
  · rw [periodicBump_zero O C x h]
    exact ⟨le_rfl, zero_le_one⟩

theorem periodicBump_one_of_inner (C : NativeMaskChart O) (x : Coord)
    (h : x ∈ C.inner O) : C.periodicBump O x=1 := by
  have hc : x ∈ closedBall C.center C.bump.rOut :=
    mem_closedBall.mpr ((mem_ball.mp h).le.trans C.bump.rIn_lt_rOut.le)
  have hz : x-latticeVector 0 ∈ closedBall C.center C.bump.rOut := by simpa using hc
  rw [periodicBump_readback O C x 0 hz, latticeVector_zero, sub_zero]
  exact C.bump.one_of_mem_closedBall (ball_subset_closedBall h)

variable {K : Set Coord}

def atlasSum (A : FiniteNativeMaskAtlas O K) (x : Coord) : ℝ :=
  ∑ C ∈ A.charts, C.periodicBump O x

def atlasExterior (A : FiniteNativeMaskAtlas O K) (x : Coord) : ℝ :=
  ∏ C ∈ A.charts, (1 - C.periodicBump O x)

def atlasDenom (A : FiniteNativeMaskAtlas O K) (x : Coord) : ℝ :=
  atlasSum O A x + atlasExterior O A x

def atlasWeight (A : FiniteNativeMaskAtlas O K) (C : NativeMaskChart O) (x : Coord) : ℝ :=
  C.periodicBump O x / atlasDenom O A x

def exteriorWeight (A : FiniteNativeMaskAtlas O K) (x : Coord) : ℝ :=
  atlasExterior O A x / atlasDenom O A x

theorem atlasDenom_pos (A : FiniteNativeMaskAtlas O K) (x : Coord) :
    0 < atlasDenom O A x := by
  classical
  have nonneg (C : NativeMaskChart O) : 0≤C.periodicBump O x := (periodicBump_unit_interval O C x).1
  have s : 0 ≤ atlasSum O A x := Finset.sum_nonneg fun C _ => nonneg C
  have e : 0 ≤ atlasExterior O A x := Finset.prod_nonneg
    (fun C _ => sub_nonneg.mpr (periodicBump_unit_interval O C x).2)
  rcases s.eq_or_lt with sh|sh
  · have all (C : NativeMaskChart O) (hC : C ∈ A.charts) : C.periodicBump O x = 0 := by
      apply le_antisymm _ (nonneg C)
      have le := Finset.single_le_sum (f := fun C => C.periodicBump O x) (fun j _ => nonneg j) hC
      exact le.trans sh.ge
    have one : atlasExterior O A x=1 := by
      unfold atlasExterior
      exact Finset.prod_eq_one (fun C hC => by rw [all C hC,sub_zero])
    simp [atlasDenom,← sh,one]
  · exact add_pos_of_pos_of_nonneg sh e

theorem atlasDenom_smooth (A : FiniteNativeMaskAtlas O K) : ContDiff ℝ ∞ (atlasDenom O A) :=
  (ContDiff.sum fun C _ => periodicBump_smooth O C).add
    (contDiff_prod fun C _ => contDiff_const.sub (periodicBump_smooth O C))

theorem atlasDenom_periodic (A : FiniteNativeMaskAtlas O K) (j : Lattice) (x : Coord) :
    atlasDenom O A (x + latticeVector j) = atlasDenom O A x := by
  simp only [atlasDenom,atlasSum,atlasExterior,periodicBump_periodic]

theorem atlasWeight_smooth (A : FiniteNativeMaskAtlas O K) (C : NativeMaskChart O) :
    ContDiff ℝ ∞ (atlasWeight O A C) :=
  (periodicBump_smooth O C).div (atlasDenom_smooth O A) (fun x => (atlasDenom_pos O A x).ne')

theorem exteriorWeight_smooth (A : FiniteNativeMaskAtlas O K) :
    ContDiff ℝ ∞ (exteriorWeight O A) :=
  (contDiff_prod fun C _ => contDiff_const.sub (periodicBump_smooth O C)).div
    (atlasDenom_smooth O A) (fun x => (atlasDenom_pos O A x).ne')

theorem atlasWeights_periodic (A : FiniteNativeMaskAtlas O K) (j : Lattice) (x : Coord) :
    (∀ C, atlasWeight O A C (x + latticeVector j) = atlasWeight O A C x) ∧
    exteriorWeight O A (x + latticeVector j) = exteriorWeight O A x := by
  simp only [atlasWeight,exteriorWeight,atlasDenom_periodic,atlasExterior,periodicBump_periodic,
    implies_true, and_self]

theorem atlas_partitions_with_exterior (A : FiniteNativeMaskAtlas O K) (x : Coord) :
    (∑ C ∈ A.charts, atlasWeight O A C x) + exteriorWeight O A x = 1 := by
  unfold atlasWeight exteriorWeight
  rw [← Finset.sum_div,← add_div]
  exact div_self (atlasDenom_pos O A x).ne'

theorem atlas_no_exterior_on_inner_cover (A : FiniteNativeMaskAtlas O K) (x : Coord)
    (hx : x ∈ ⋃ C ∈ A.charts, C.inner O) :
    exteriorWeight O A x=0 ∧ (∑ C ∈ A.charts, atlasWeight O A C x)=1 := by
  classical
  obtain ⟨C,hC,hi⟩ := mem_iUnion₂.mp hx
  have p : C.periodicBump O x=1 := periodicBump_one_of_inner O C x hi
  have z : atlasExterior O A x=0 := Finset.prod_eq_zero hC (by rw [p,sub_self])
  have e : exteriorWeight O A x=0 := by simp [exteriorWeight,z]
  exact ⟨e,by simpa only [e,add_zero] using atlas_partitions_with_exterior O A x⟩

theorem active_mask_reads_own_native_chart (A : FiniteNativeMaskAtlas O K) (C : NativeMaskChart O)
    (x : Coord) (act : atlasWeight O A C x≠0) :
    ∃! k : Lattice, x - latticeVector k ∈ closedBall C.center C.bump.rOut ∧
      x - latticeVector k ∈ O C.nativeIndex := by
  have h : x ∈ translates C.center C.bump.rOut := by
    by_contra H
    exact act (by simp [atlasWeight,periodicBump_zero O C x H])
  obtain ⟨k,hk⟩ := h
  exact ⟨k,⟨hk,C.closed_in_native hk⟩,fun l hl => lattice_translate_unique C.small hl.1 hk⟩

#print axioms finite_native_mask_atlas
#print axioms atlas_partitions_with_exterior
#print axioms atlas_no_exterior_on_inner_cover
#print axioms active_mask_reads_own_native_chart

end
end RingMask
end SAQG.Sections.Gravity.Smooth9
