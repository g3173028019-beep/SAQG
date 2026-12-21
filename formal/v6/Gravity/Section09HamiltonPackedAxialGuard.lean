import Gravity.Section09HamiltonPackedAxialBundle

/-! The C0 displacement and C1 inversion guards are open on the
actual packed immersion/coordinate/exterior state, not only after
forgetting the other state coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open scoped Topology
namespace SAQG.Sections.Gravity.Hamilton09

variable {E ACarrier : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup ACarrier] [Module ℝ ACarrier] [UniformSpace ACarrier]

private instance : CompactSpace unitCell :=
  isCompact_iff_compactSpace.mp (show IsCompact unitCell from isCompact_Icc)

def commonPackedAxialGuard
    (S : RealTorusCinf PackedSectionSlot E) (A : RealTorusCinf (Fin 4) ACarrier) (ε : ℝ) : Set E :=
  {x | commonPackedAxialState S A x∈packedAxialSmallSet A ∧
    ‖A.jetOnUnitCell 0 (commonPackedAxialState S A x)‖<ε}

theorem original_common_packed_axial_state_continuous
    (S : RealTorusCinf PackedSectionSlot E) (A : RealTorusCinf (Fin 4) ACarrier)
    (route : StandardLinearTorusRoute S A) :
    Continuous (commonPackedAxialState S A) := by
  obtain ⟨J,J0,JC,_,_⟩ := route univ (commonPackedAxialState S A)
    packedForwardAxisRead isOpen_univ
    (fun x _ q=>congrFun (periodicLinearRouteOf_exact S A packedForwardAxisRead x) q)
  let v : Fin 0→E := fun i=>Fin.elim0 i
  let a : E→E×(Fin 0→E) := fun x=>(x,v)
  have C : Continuous a := continuous_id.prodMk continuous_const
  have M : MapsTo a (univ : Set E) ((univ : Set E)×ˢuniv) :=
    fun x h=>⟨h,mem_univ _⟩
  exact continuousOn_univ.mp (((JC 0).comp C.continuousOn M).congr
    (fun x hx=>(J0 x hx v).symm))

theorem original_common_packed_axial_guard_open
    (S : RealTorusCinf PackedSectionSlot E) (A : RealTorusCinf (Fin 4) ACarrier)
    (route : StandardLinearTorusRoute S A) (ε : ℝ) :
    IsOpen (commonPackedAxialGuard S A ε) := by
  have C := original_common_packed_axial_state_continuous S A route
  exact ((original_packed_axial_small_set_open A).preimage C).inter
    (isOpen_lt ((continuous_norm (E:=C(unitCell,PeriodicDerivative (Fin 4) 0))).comp
      ((A.continuous_jetOnUnitCell 0).comp C)) continuous_const)

theorem original_common_packed_axial_guard_contains_reference
    (S : RealTorusCinf PackedSectionSlot E) (A : RealTorusCinf (Fin 4) ACarrier)
    (ε : ℝ) (pos : 0<ε) : (0:E)∈commonPackedAxialGuard S A ε := by
  have Z : commonPackedAxialState S A 0=0 := by
    apply A.separate
    rw [commonPackedAxialState,periodicLinearRouteOf_exact,map_zero,map_zero]
    funext q
    exact map_zero packedForwardAxisRead
  have N (j : ℕ) : ‖(0 : C(unitCell,PeriodicDerivative (Fin 4) j))‖≤0 :=
    (ContinuousMap.norm_le _ le_rfl).mpr (fun q=>by
      change ‖(0:PeriodicDerivative (Fin 4) j)‖≤0
      rw [norm_zero])
  refine ⟨?_,?_⟩
  · change ‖A.jetOnUnitCell 1 (commonPackedAxialState S A 0)‖<1
    rw [Z,map_zero]
    exact (N 1).trans_lt zero_lt_one
  · change ‖A.jetOnUnitCell 0 (commonPackedAxialState S A 0)‖<ε
    rw [Z,map_zero]
    exact (N 0).trans_lt pos

#print axioms original_common_packed_axial_state_continuous
#print axioms original_common_packed_axial_guard_open
#print axioms original_common_packed_axial_guard_contains_reference
end SAQG.Sections.Gravity.Hamilton09
