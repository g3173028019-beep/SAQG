import Gravity.Section09HamiltonTameCalculus
import Mathlib.Topology.ContinuousMap.Compact

/-! Uniform finite-jet observations are continuous in the same periodic
Fréchet carrier used for the Hamilton map. This supplies the topology
link without asking for separate continuity of each derivative table. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff NNReal
namespace SAQG.Sections.Gravity.Hamilton09

variable {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E] [UniformSpace E]

abbrev PeriodicDerivative (I : Type*) [Fintype I] (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => TorusCover) (I → ℝ)

private theorem unitCellCompact : IsCompact unitCell := isCompact_Icc
private instance : CompactSpace unitCell := isCompact_iff_compactSpace.mp unitCellCompact
private instance : Nonempty unitCell := ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩⟩

private theorem norm_iterated_le_realFieldCk (S : RealTorusCinf I E)
    (u : E) {n k : ℕ} (hn : n ≤ k) (x : unitCell) :
    ‖iteratedFDeriv ℝ n (S.read u) x‖ ≤ realFieldCk k (S.read u) := by
  unfold realFieldCk
  refine le_csSup (s:={r : ℝ | ∃ (j : ℕ) (x : TorusCover), j ≤ k ∧ x∈unitCell ∧
    r=‖iteratedFDeriv ℝ j (S.read u) x‖}) ?_ ⟨n,x,hn,x.property,rfl⟩
  let f (j : Fin (k+1)) := (fun x : TorusCover => ‖iteratedFDeriv ℝ (j : ℕ) (S.read u) x‖) '' unitCell
  have hc (j : Fin (k+1)) : IsCompact (f j) :=
    unitCellCompact.image ((S.smooth u).continuous_iteratedFDeriv (by simp)).norm
  refine ((isCompact_iUnion hc).bddAbove).mono ?_
  rintro r ⟨j,y,jk,hy,rfl⟩
  exact mem_iUnion.mpr ⟨⟨j,Nat.lt_succ_of_le jk⟩,⟨y,hy,rfl⟩⟩

/-- Full derivative tensor over the closed fundamental cell, not merely
separate continuity of point evaluations. -/
def RealTorusCinf.jetOnUnitCell (S : RealTorusCinf I E) (n : ℕ) :
    E →ₗ[ℝ] C(unitCell, PeriodicDerivative I n) where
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

theorem RealTorusCinf.continuous_jetOnUnitCell (S : RealTorusCinf I E) (n : ℕ) :
    Continuous (S.jetOnUnitCell n) := by
  obtain ⟨b,d,G⟩ := S.gradesAgree.2
  let k := max b n
  obtain ⟨c,hc,Gc⟩ := G k (le_max_left ..)
  have B (u : E) : ‖S.jetOnUnitCell n u‖ ≤ c * S.grade (k+d) u := by
    apply (ContinuousMap.norm_le_of_nonempty _).mpr
    intro x
    exact (norm_iterated_le_realFieldCk S u (le_max_right b n) x).trans (Gc u)
  apply S.graded.topology.continuous_normedSpace_rng (𝕝₂:=ℝ)
    (C(unitCell, PeriodicDerivative I n)) (S.jetOnUnitCell n)
  refine ⟨{k+d},⟨c,hc.le⟩,?_⟩
  intro u
  rw [Finset.sup_singleton]
  let cNN : ℝ≥0 := ⟨c,hc.le⟩
  change ‖S.jetOnUnitCell n u‖ ≤ (cNN • S.graded.seminorms (k+d)) u
  rw [smul_apply,NNReal.smul_def]
  change ‖S.jetOnUnitCell n u‖ ≤ c * S.grade (k+d) u
  exact B u

#print axioms RealTorusCinf.continuous_jetOnUnitCell
end SAQG.Sections.Gravity.Hamilton09
