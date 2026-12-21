import Gravity.Section09HamiltonDirectForwardMatchedAtlas
import Gravity.Section09HamiltonRingCenteredAtlas

/-! Fixed smooth output cutoff on the original physical tube. Its closed
support is contained in the periodic saturation of the native inner
forward atlas. The exterior is free outside, and χ=1 on a smaller
positive transverse tube around the entire original angular period. -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialExterior
open SAQG.Sections.Gravity.Smooth9.RingMask
variable {ι : Type*}

def fixedOutputWindowFromAuxiliary
    (W : Set Coord) (B : FiniteNativeMaskAtlas (fun _ : Unit=>W) normalizedRing) :
    PhysicalTargetWeight where
  value := fun x=>1-atlasExterior (fun _ : Unit=>W) B x
  smooth := contDiff_const.sub
    (contDiff_prod fun C _=>contDiff_const.sub (periodicBump_smooth (fun _ : Unit=>W) C))
  periodic := by
    intro x k
    simp only [atlasExterior,show torusLattice k=latticeVector k from rfl,periodicBump_periodic]

theorem original_fixed_output_window_from_actual_full_ring
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O normalizedRing) :
    ∃ χ : PhysicalTargetWeight, ∃ δ>0,
      (∀ x∈tsupport χ.value,∃ k : Lattice,x-latticeVector k∈⋃ C∈N.charts,C.inner O) ∧
      (∀ x∈tsupport χ.value,∑ C∈N.charts,atlasWeight O N C x=1) ∧
      (∀ q∈ball (0:Lateral) δ ×ˢ initialAngularPeriod,
        normalizedPhysicalSite q∈⋃ C∈N.charts,C.inner O ∧ χ.value (normalizedPhysicalSite q)=1) := by
  classical
  let W := ⋃ C∈N.charts,C.inner O
  have Wo : IsOpen W := isOpen_iUnion fun _=>isOpen_iUnion fun _=>isOpen_ball
  let O' : Unit→Set Coord := fun _=>W
  have cover : normalizedRing⊆⋃ i,O' i := by
    intro x hx
    exact mem_iUnion.mpr ⟨(),N.covers hx⟩
  obtain ⟨B⟩ := finite_native_mask_atlas O' normalized_ring_compact (fun _=>Wo) cover
  let χ := fixedOutputWindowFromAuxiliary W B
  let H := ⋃ C∈B.charts,translates C.center C.bump.rOut
  have closedH : IsClosed H := isClosed_biUnion_finset (fun C _=>translates_isClosed C.center C.bump.rOut)
  have baseSupport : tsupport χ.value⊆H := by
    apply closure_minimal _ closedH
    intro x hx
    by_contra nH
    have bzero (C : NativeMaskChart O') (hC : C∈B.charts) : C.periodicBump O' x=0 :=
      periodicBump_zero O' C x (fun q=>nH (mem_iUnion₂.mpr ⟨C,hC,q⟩))
    have E : atlasExterior O' B x=1 := by
      unfold atlasExterior
      exact Finset.prod_eq_one (fun C hC=>by rw [bzero C hC,sub_zero])
    exact (Function.mem_support.mp hx) (show 1-atlasExterior O' B x=0 by rw [E,sub_self])
  have windowRep (x : Coord) (hx : x∈tsupport χ.value) : ∃ k : Lattice,x-latticeVector k∈W := by
    obtain ⟨C,_,⟨k,hk⟩⟩ := mem_iUnion₂.mp (baseSupport hx)
    exact ⟨k,C.closed_in_native hk⟩
  let J := ⋃ C∈B.charts,C.inner O'
  have jOpen : IsOpen J := isOpen_iUnion fun _=>isOpen_iUnion fun _=>isOpen_ball
  let V := normalizedPhysicalSite ⁻¹' J
  have vOpen : IsOpen V := jOpen.preimage normalized_physical_site_continuous
  have sel : physicalRing⊆V := fun p hp=>B.covers ⟨p,hp,rfl⟩
  obtain ⟨A,Y,aOpen,_,a0,HY,sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc vOpen sel
  have a : (0:Lateral)∈A := a0 (by simp)
  obtain ⟨δ,hδ,dA⟩ := Metric.mem_nhds_iff.mp (aOpen.mem_nhds a)
  refine ⟨χ,δ,hδ,windowRep,fun x hx=>
    original_direct_forward_periodic_partition_of_representative O N x (windowRep x hx),?_⟩
  intro q hq
  have Q : normalizedPhysicalSite q∈J := sub ⟨dA hq.1,HY hq.2⟩
  obtain ⟨C,hC,hInner⟩ := mem_iUnion₂.mp Q
  have inBall : normalizedPhysicalSite q∈closedBall C.center C.bump.rOut :=
    mem_closedBall.mpr ((mem_ball.mp hInner).le.trans C.bump.rIn_lt_rOut.le)
  have z : atlasExterior O' B (normalizedPhysicalSite q)=0 := by
    unfold atlasExterior
    exact Finset.prod_eq_zero hC (by rw [periodicBump_one_of_inner O' C _ hInner,sub_self])
  exact ⟨C.closed_in_native inBall,by change 1-atlasExterior O' B _=1; rw [z,sub_zero]⟩

#print axioms original_fixed_output_window_from_actual_full_ring
end SAQG.Sections.Gravity.Hamilton09
