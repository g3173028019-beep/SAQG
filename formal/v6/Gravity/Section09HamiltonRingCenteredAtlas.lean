import Section09PhysicalRingAtlas

/-! Select the original native masks with centers on the true ring.
This prevents the artificial torus coordinates from introducing
non-angular deck identifications in any active physical overlap. -/
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff BigOperators
namespace SAQG.Sections.Gravity.Smooth9.RingMask
open SAQG.Sections.Gravity.MaterialExterior
open SAQG.Sections.Gravity.QuietAnalyticChart

variable {ι : Type*}

theorem finite_native_mask_atlas_centered (O : ι→Set Coord) {K : Set Coord}
    (cpt : IsCompact K) (o : ∀ i, IsOpen (O i)) (cover : K⊆⋃ i,O i) :
    ∃ A : FiniteNativeMaskAtlas O K, ∀ C∈A.charts,C.center∈K := by
  classical
  let N := {C : NativeMaskChart O // C.center∈K}
  have all : K⊆⋃ C : N, C.1.inner O := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hx)
    obtain ⟨ε,hε,B⟩ := Metric.mem_nhds_iff.mp ((o i).mem_nhds hi)
    let r := min (ε/2) (1/4)
    have hr : 0<r := lt_min (by positivity) (by norm_num)
    have hsmall : r<1/2 := (min_le_right _ _).trans_lt (by norm_num)
    have hle : r<ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    let b : ContDiffBump x := ⟨r/2,r,by positivity,half_lt_self hr⟩
    let C : NativeMaskChart O :=
      ⟨i,x,b,hsmall,fun y hy=>B (mem_ball.mpr ((mem_closedBall.mp hy).trans_lt hle))⟩
    exact mem_iUnion.mpr ⟨⟨C,hx⟩,mem_ball_self (by change 0<r/2; positivity)⟩
  obtain ⟨s,hs⟩ := cpt.elim_finite_subcover (fun C : N => C.1.inner O)
    (fun _ => isOpen_ball) all
  let A : FiniteNativeMaskAtlas O K :=
    ⟨s.image Subtype.val,by
      intro x hx
      obtain ⟨C,hC⟩ := mem_iUnion.mp (hs hx)
      obtain ⟨hCs,hxC⟩ := mem_iUnion.mp hC
      exact mem_iUnion.mpr ⟨C.1,mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨C,hCs,rfl⟩,hxC⟩⟩⟩
  refine ⟨A,fun C hC=>?_⟩
  obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hC
  exact D.2

theorem normalizedRing_nonangular_center_zero {c : Coord} (hc : c∈normalizedRing)
    (i : Fin 4) (hi : i≠3) : c i=0 := by
  obtain ⟨⟨l,y⟩,h,rfl⟩ := hc
  have hl : l=0 := h.1
  subst l
  fin_cases i <;> try contradiction
  all_goals rfl

theorem original_ring_centered_atlas_nonangular_representatives (O : ι→Set Coord)
    (o : ∀ i,IsOpen (O i)) (cover : normalizedRing⊆⋃ i,O i) :
    ∃ A : FiniteNativeMaskAtlas O normalizedRing,
      (∀ C∈A.charts,C.center∈normalizedRing) ∧
      ∀ C∈A.charts, ∀ q∈closedBall C.center C.bump.rOut, ∀ i≠3, |q i|<1/2 := by
  obtain ⟨A,center⟩ := finite_native_mask_atlas_centered O normalized_ring_compact o cover
  refine ⟨A,center,fun C hC q hq i hi=>?_⟩
  have e := normalizedRing_nonangular_center_zero (center C hC) i hi
  have b : ‖(q-C.center) i‖ ≤ ‖q-C.center‖ := norm_le_pi_norm _ _
  have s : ‖q-C.center‖ ≤ C.bump.rOut := by rwa [←dist_eq_norm]
  have B : ‖(q-C.center) i‖<1/2 := (b.trans s).trans_lt C.small
  simpa only [Pi.sub_apply,e,sub_zero,Real.norm_eq_abs] using B

/-- Use the chosen physical centers when shrinking to a positive full
ring collar; the partition conclusion is on the whole angular period. -/
theorem original_centered_physical_ring_partition (O : ι→Set Spacetime)
    (openChart : ∀ i,IsOpen (O i))
    (ringCover : ∀ y∈initialAngularPeriod, ∃ i,registeredPhysicalSite (0,y)∈O i) :
    ∃ A : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing,
      (∀ C∈A.charts,C.center∈normalizedRing) ∧
      (∀ C∈A.charts,∀ q∈closedBall C.center C.bump.rOut,∀ i≠3, |q i|<1/2) ∧
      ∃ δ>0, ∀ p∈ball (0 : Lateral) δ ×ˢ initialAngularPeriod,
        exteriorWeight (physicalChartDomains O) A (normalizedPhysicalSite p)=0 ∧
        ∑ C∈A.charts, atlasWeight (physicalChartDomains O) A C (normalizedPhysicalSite p)=1 := by
  let D := physicalChartDomains O
  have opens (i : ι) : IsOpen (D i) := (openChart i).preimage spacetimeChart.symm.continuous
  have cover : normalizedRing ⊆ ⋃ i, D i := by
    rintro _ ⟨⟨l,y⟩,hr,rfl⟩
    obtain ⟨i,hi⟩ := ringCover y hr.2
    have h0 : l=0 := hr.1
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    change spacetimeChart.symm (spacetimeChart (registeredPhysicalSite (l,y))) ∈ O i
    simpa only [ContinuousLinearEquiv.symm_apply_apply,h0] using hi
  obtain ⟨A,centers,narrow⟩ := original_ring_centered_atlas_nonangular_representatives D opens cover
  let U : Set Coord := ⋃ C ∈ A.charts, C.inner D
  have uo : IsOpen U := isOpen_iUnion fun _=>isOpen_iUnion fun _=>isOpen_ball
  let V : Set LiftedTube := normalizedPhysicalSite ⁻¹' U
  have vo : IsOpen V := uo.preimage normalized_physical_site_continuous
  have sel : physicalRing ⊆ V := fun p hp=>A.covers ⟨p,hp,rfl⟩
  obtain ⟨W,Y,wo,_,w0,hY,hWY⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc vo sel
  have w : (0 : Lateral)∈W := w0 (by simp)
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (wo.mem_nhds w)
  exact ⟨A,centers,narrow,δ,hδ,fun p hp=>
    atlas_no_exterior_on_inner_cover D A _ (hWY ⟨sub hp.1,hY hp.2⟩)⟩

#print axioms original_centered_physical_ring_partition
#print axioms original_ring_centered_atlas_nonangular_representatives
end SAQG.Sections.Gravity.Smooth9.RingMask
