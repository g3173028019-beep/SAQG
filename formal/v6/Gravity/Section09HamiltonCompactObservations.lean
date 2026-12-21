import Gravity.Section09HamiltonPeriodicRowEvaluation

/-! Compact-open C^k observations in any lifted finite coordinate chart.
The norm bound is derived by the exact deck law of the derivative,
without requiring the fundamental-point selection to be continuous. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace SAQG.Sections.Gravity.Hamilton09

variable {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E] [UniformSpace E]

theorem RealTorusCinf.derivative_periodic (S : RealTorusCinf I E) (u : E)
    (n : ℕ) (q : TorusCover) (k : Fin 4→ℤ) :
    iteratedFDeriv ℝ n (S.read u) (q+torusLattice k) = iteratedFDeriv ℝ n (S.read u) q := by
  rw [←iteratedFDeriv_comp_add_right]
  exact congrFun (congrArg (iteratedFDeriv ℝ n) (funext fun x => S.periodic u x k)) q

def RealTorusCinf.jetOnCompact (S : RealTorusCinf I E) (n : ℕ) (K : Set TorusCover) :
    E →ₗ[ℝ] C(K, PeriodicDerivative I n) where
  toFun u := ⟨fun x => iteratedFDeriv ℝ n (S.read u) x,
    ((S.smooth u).continuous_iteratedFDeriv (by simp)).comp continuous_subtypeVal⟩
  map_add' a b := by
    ext x : 1
    simp only [add_apply, ContinuousMap.coe_mk, map_add]
    exact iteratedFDeriv_add_apply ((S.smooth a).contDiffAt.of_le (by simp))
      ((S.smooth b).contDiffAt.of_le (by simp))
  map_smul' t a := by
    ext x : 1
    simp only [smul_apply, ContinuousMap.coe_mk, map_smul, RingHom.id_apply]
    exact iteratedFDeriv_const_smul_apply ((S.smooth a).contDiffAt.of_le (by simp))

theorem RealTorusCinf.continuous_jetOnCompact (S : RealTorusCinf I E)
    (n : ℕ) (K : Set TorusCover) (hK : IsCompact K) :
    Continuous (S.jetOnCompact n K) := by
  let : IsTopologicalAddGroup E := S.graded.topologicalAdd
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : CompactSpace unitCell := isCompact_iff_compactSpace.mp (show IsCompact unitCell from isCompact_Icc)
  let p := (normSeminorm ℝ C(K,PeriodicDerivative I n)).comp (S.jetOnCompact n K)
  let q := (normSeminorm ℝ C(unitCell,PeriodicDerivative I n)).comp (S.jetOnUnitCell n)
  have B : p ≤ q := by
    intro u
    change ‖S.jetOnCompact n K u‖ ≤ ‖S.jetOnUnitCell n u‖
    apply (ContinuousMap.norm_le (S.jetOnCompact n K u) (norm_nonneg (S.jetOnUnitCell n u))).mpr
    intro x
    let y := fundamentalPoint (x : TorusCover)
    have e : (S.jetOnCompact n K u) x = (S.jetOnUnitCell n u) y := by
      change iteratedFDeriv ℝ n (S.read u) (x : TorusCover) =
        iteratedFDeriv ℝ n (S.read u) (y : TorusCover)
      calc
        _ = iteratedFDeriv ℝ n (S.read u) ((y : TorusCover)+torusLattice (fun i=>⌊(x : TorusCover) i⌋)) :=
          congrArg _ (original_fundamental_point_plus_lattice (x : TorusCover)).symm
        _ = _ := S.derivative_periodic u n _ _
    rw [e]
    exact ContinuousMap.norm_coe_le_norm _ _
  have C : Continuous q := by
    change Continuous (fun u => ‖S.jetOnUnitCell n u‖)
    exact (continuous_norm (E:=C(unitCell,PeriodicDerivative I n))).comp (S.continuous_jetOnUnitCell n)
  have D : Continuous p := Seminorm.continuous_of_le C B
  refine WithSeminorms.continuous_of_continuous_comp
    (norm_withSeminorms ℝ C(K, PeriodicDerivative I n)) (S.jetOnCompact n K) ?_
  intro j
  cases j
  exact D

#print axioms RealTorusCinf.derivative_periodic
#print axioms RealTorusCinf.continuous_jetOnCompact
end SAQG.Sections.Gravity.Hamilton09
