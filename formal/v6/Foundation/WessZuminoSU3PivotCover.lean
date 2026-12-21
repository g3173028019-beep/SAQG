import Foundation.WessZuminoSU3Trivialization

/-! The positive-pivot section plus an even cyclic permutation covers
the actual S^5 of unit last columns. A second section is obtained
by explicitly transporting the first, not by postulating surjectivity.
This is still below the bundle-to-Serre-fibration exact sequence. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino ComplexConjugate
namespace SAQG.Foundation.WessZumino

def su3EvenCycle : Mat3 := !![0,1,0;0,0,1;1,0,0]

def su3CycleColumn (v : SU3Column) : SU3Column := ![v 1,v 2,v 0]

theorem su3EvenCycle_specialUnitary :
    su3EvenCycle ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [su3EvenCycle,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
        Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,dotProduct,Matrix.one_apply]
  · norm_num [su3EvenCycle,Matrix.det_fin_three]

theorem su3EvenCycle_mulVec (v : SU3Column) :
    su3EvenCycle.mulVec v = su3CycleColumn v := by
  funext i
  fin_cases i <;> simp [su3EvenCycle,su3CycleColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

theorem su3EvenCycle_star_mulVec (v : SU3Column) :
    (star su3EvenCycle).mulVec (su3CycleColumn v) = v := by
  funext i
  fin_cases i <;> simp [su3EvenCycle,su3CycleColumn,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

theorem su3CycleColumn_unit (v : SU3Column) (hv : IsSU3UnitColumn v) :
    IsSU3UnitColumn (su3CycleColumn v) := by
  change ‖v 1‖^2+‖v 2‖^2+‖v 0‖^2=1
  change ‖v 0‖^2+‖v 1‖^2+‖v 2‖^2=1 at hv
  linarith

noncomputable def su3AltPivotOpen : Set SU3Column := su3CycleColumn ⁻¹' su3PivotOpen

theorem su3PivotOpen_cover (v : SU3Column) (hv : IsSU3UnitColumn v) :
    v ∈ su3PivotOpen ∪ su3AltPivotOpen := by
  by_cases h : 0 < ‖v 0‖^2+‖v 2‖^2
  · exact Or.inl (by simpa [su3PivotOpen,su3PivotSquare,Complex.normSq_eq_norm_sq] using h)
  · right
    change 0 < Complex.normSq (v 1)+Complex.normSq (v 0)
    simp only [Complex.normSq_eq_norm_sq]
    have h02 : ‖v 0‖^2+‖v 2‖^2=0 := le_antisymm (not_lt.mp h) (by positivity)
    change ‖v 0‖^2+‖v 1‖^2+‖v 2‖^2=1 at hv
    nlinarith [sq_nonneg ‖v 0‖,sq_nonneg ‖v 2‖]

noncomputable def su3AltPivotSection (v : SU3Column) : Mat3 :=
  star su3EvenCycle * su3PivotSection (su3CycleColumn v)

theorem su3AltPivotSection_specialUnitary (v : SU3Column) (hv : v ∈ su3AltPivotOpen)
    (hu : IsSU3UnitColumn v) :
    su3AltPivotSection v ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  let g : Matrix.specialUnitaryGroup (Fin 3) ℂ := ⟨su3EvenCycle,su3EvenCycle_specialUnitary⟩
  exact mul_mem (star g).property
    (su3PivotSection_specialUnitary (su3CycleColumn v) hv (su3CycleColumn_unit v hu))

theorem su3AltPivotSection_lastColumn (v : SU3Column) (hv : v ∈ su3AltPivotOpen) :
    su3LastColumn (su3AltPivotSection v) = v := by
  rw [su3AltPivotSection,su3LastColumn_mul,su3PivotSection_lastColumn _ hv,
    su3EvenCycle_star_mulVec]

noncomputable def su3CycleColumnCLM : SU3Column →L[ℝ] SU3Column :=
  (show SU3Column →ₗ[ℝ] SU3Column from
    { toFun := su3CycleColumn
      map_add' v w := by funext i; fin_cases i <;> rfl
      map_smul' c v := by funext i; fin_cases i <;> rfl }).toContinuousLinearMap

theorem su3AltPivotOpen_isOpen : IsOpen su3AltPivotOpen :=
  su3PivotOpen_isOpen.preimage su3CycleColumnCLM.continuous

theorem su3AltPivotSection_contDiffOn (n : WithTop ℕ∞) :
    ContDiffOn ℝ n su3AltPivotSection su3AltPivotOpen := by
  have hs : ContDiffOn ℝ n (fun v => su3PivotSection (su3CycleColumn v)) su3AltPivotOpen :=
    (su3PivotSection_contDiffOn n).comp su3CycleColumnCLM.contDiff.contDiffOn (fun _ h => h)
  exact contDiffOn_const.mul hs

theorem su3LastColumn_surjective_unit (v : SU3Column) (hv : IsSU3UnitColumn v) :
    ∃ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, su3LastColumn U = v := by
  rcases su3PivotOpen_cover v hv with h | h
  · exact ⟨su3PivotSection v,su3PivotSection_specialUnitary v h hv,su3PivotSection_lastColumn v h⟩
  · exact ⟨su3AltPivotSection v,su3AltPivotSection_specialUnitary v h hv,su3AltPivotSection_lastColumn v h⟩

end SAQG.Foundation.WessZumino
