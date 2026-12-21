import Gravity.Section09HamiltonPeriodicObservations
import Mathlib.Algebra.Order.Floor.Ring

/-! Read each actual row on the full periodic cover using the checked
zero-order compact-cell jet, rather than assuming scalar evaluation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
open Set
open scoped ContDiff
namespace SAQG.Sections.Gravity.Hamilton09

variable {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E] [UniformSpace E]

theorem RealTorusCinf.continuous_read_value_on_cell (S : RealTorusCinf I E) (q : unitCell) :
    Continuous (fun x : E=>S.read x q) := by
  let v : Fin 0→TorusCover := fun j=>Fin.elim0 j
  let ev : PeriodicDerivative I 0→(I→ℝ) := fun d=>d v
  have evC : Continuous ev := continuous_eval_const v
  have C : Continuous (fun x : E=>ev ((S.jetOnUnitCell 0 x) q)) :=
    evC.comp ((continuous_eval_const q).comp (S.continuous_jetOnUnitCell 0))
  exact C

def fundamentalPoint (q : TorusCover) : unitCell :=
  ⟨fun i=>Int.fract (q i),⟨fun i=>Int.fract_nonneg (q i),fun i=>(Int.fract_lt_one (q i)).le⟩⟩

theorem original_fundamental_point_plus_lattice (q : TorusCover) :
    ((fundamentalPoint q : unitCell) : TorusCover)+torusLattice (fun i=>⌊q i⌋)=q := by
  funext i
  exact sub_add_cancel (q i) ((⌊q i⌋ : ℤ) : ℝ)

theorem RealTorusCinf.continuous_read_value (S : RealTorusCinf I E) (q : TorusCover) :
    Continuous (fun x : E=>S.read x q) := by
  have eq (x : E) : S.read x q=S.read x (fundamentalPoint q) := by
    exact (congrArg (S.read x) (original_fundamental_point_plus_lattice q).symm).trans
      (S.periodic x (fundamentalPoint q) (fun i=>⌊q i⌋))
  rw [funext eq]
  exact S.continuous_read_value_on_cell (fundamentalPoint q)

theorem RealTorusCinf.continuous_read_row (S : RealTorusCinf I E)
    (q : TorusCover) (r : I) :
    Continuous (fun x : E=>S.read x q r) :=
  (continuous_apply r).comp (S.continuous_read_value q)

#print axioms RealTorusCinf.continuous_read_value_on_cell
#print axioms original_fundamental_point_plus_lattice
#print axioms RealTorusCinf.continuous_read_value
#print axioms RealTorusCinf.continuous_read_row
end SAQG.Sections.Gravity.Hamilton09
