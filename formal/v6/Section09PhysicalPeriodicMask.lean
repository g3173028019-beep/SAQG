import Smooth9Chart
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.Pi

/-! §9, 2827–2836. Normalized integer chart translates. A zero
outside the closed support is a smooth extension, not an extra
physical chart. All sums over the lattice are locally finite. -/
open Set Filter Metric Function Finset
open scoped ContDiff BigOperators Topology

namespace SAQG.Sections.Gravity.Smooth9
namespace RingMask

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
noncomputable section

abbrev Coord := Fin 4 → ℝ
abbrev Lattice := Fin 4 → ℤ

def latticeVector (k : Lattice) : Coord := fun i => k i

theorem latticeVector_add (k l : Lattice) :
    latticeVector (k + l) = latticeVector k + latticeVector l := by
  ext i
  exact Int.cast_add _ _

@[simp] theorem latticeVector_zero : latticeVector 0 = 0 := by
  ext i
  exact Int.cast_zero

def translates (c : Coord) (r : ℝ) : Set Coord :=
  {x | ∃ k : Lattice, x - latticeVector k ∈ closedBall c r}

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- No convergence condition is added to the fields: the periodization
is an actual finite sum near each point of the covering plane. -/
def periodize (F : P × Coord → V) (x : P × Coord) : V :=
  ∑ᶠ k : Lattice, F (x.1, x.2 - latticeVector k)

private theorem lattice_bounds (c x : Coord) (r : ℝ) :
    ∃ s : Finset Lattice, ∀ y ∈ ball x 1, ∀ k : Lattice,
      y - latticeVector k ∈ closedBall c r → k ∈ s := by
  let b : ℤ := ⌈‖x‖ + ‖c‖ + r + 1⌉
  let box : Finset Lattice := Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-b) b)
  refine ⟨box, ?_⟩
  intro y hy k hk
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_Icc.mpr
  have hx : ‖y - x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hy
  have hc : ‖y - latticeVector k - c‖ ≤ r := by
    simpa only [mem_closedBall, dist_eq_norm] using hk
  have eq : latticeVector k = x - c + ((y - x) - (y - latticeVector k - c)) := by abel
  have bn : ‖latticeVector k‖ ≤ ‖x‖ + ‖c‖ + r + 1 := by
    calc
      ‖latticeVector k‖ = ‖x - c + ((y - x) - (y - latticeVector k - c))‖ :=
        congrArg norm eq
      _ ≤ ‖x - c‖ + ‖(y - x) - (y - latticeVector k - c)‖ := norm_add_le _ _
      _ ≤ (‖x‖ + ‖c‖) + (‖y - x‖ + ‖y - latticeVector k - c‖) :=
        add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ ≤ _ := by linarith
  have bi : |(k i : ℝ)| ≤ b := (norm_le_pi_norm (latticeVector k) i).trans
    (bn.trans (Int.le_ceil _))
  obtain ⟨lo, hi⟩ := abs_le.mp bi
  constructor
  · exact_mod_cast lo
  · exact_mod_cast hi

theorem translates_isClosed (c : Coord) (r : ℝ) : IsClosed (translates c r) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨s,hs⟩ := lattice_bounds c x r
  have off (k : Lattice) (_ : k ∈ s) :
      ∀ᶠ y in 𝓝 x, y - latticeVector k ∉ closedBall c r := by
    have h : x - latticeVector k ∈ (closedBall c r)ᶜ := fun z => hx ⟨k,z⟩
    exact (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
      (isClosed_closedBall.isOpen_compl.mem_nhds h)
  filter_upwards [ball_mem_nhds x zero_lt_one, (Filter.eventually_all_finset s).mpr off] with y hy ho
  intro hy'
  obtain ⟨k,hk⟩ := hy'
  exact ho k (hs y hy k hk) hk

theorem periodize_periodic (F : P × Coord → V) (j : Lattice) (p : P) (x : Coord) :
    periodize F (p, x + latticeVector j) = periodize F (p, x) := by
  unfold periodize
  rw [← finsum_comp_equiv (Equiv.addRight j)
    (f := fun k : Lattice => F (p, x + latticeVector j - latticeVector k))]
  apply finsum_congr
  intro k
  change F (p, x + latticeVector j - latticeVector (k+j)) =
    F (p, x-latticeVector k)
  apply congrArg (fun v => F (p,v))
  rw [latticeVector_add]
  abel

theorem periodize_smooth (F : P × Coord → V) (c : Coord) (r : ℝ)
    (sm : ContDiff ℝ ∞ F) (zero : ∀ p x, x ∉ closedBall c r → F (p,x) = 0) :
    ContDiff ℝ ∞ (periodize F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨s, hs⟩ := lattice_bounds c x.2 r
  have S : ContDiff ℝ ∞ (fun y : P × Coord => ∑ k ∈ s, F (y.1, y.2 - latticeVector k)) :=
    ContDiff.sum fun k _ => sm.comp (contDiff_fst.prodMk
      (contDiff_snd.sub contDiff_const))
  apply S.contDiffAt.congr_of_eventuallyEq
  have N : {y : P × Coord | y.2 ∈ ball x.2 1} ∈ 𝓝 x :=
    continuous_snd.continuousAt.preimage_mem_nhds (ball_mem_nhds x.2 zero_lt_one)
  filter_upwards [N] with y hy
  apply finsum_eq_sum_of_support_subset
  intro k hk
  classical
  by_contra H
  exact hk (zero y.1 (y.2 - latticeVector k) (fun h => H (hs y.2 hy k h)))

theorem periodize_zero_exterior (F : P × Coord → V) (c : Coord) (r : ℝ)
    (zero : ∀ p x, x ∉ closedBall c r → F (p,x)=0)
    (p : P) (x : Coord) (out : x ∉ translates c r) : periodize F (p,x)=0 := by
  unfold periodize
  rw [finsum_congr (g := fun _ : Lattice => (0:V))]
  · exact finsum_zero
  · intro k
    exact zero p _ (fun h => out ⟨k,h⟩)

/-- Radius < 1/2 makes the chart projection injective on its closed
support; this is used for literal readback of the same local field. -/
theorem lattice_translate_unique {c x : Coord} {r : ℝ} (small : r < 1/2) {k l : Lattice}
    (hk : x - latticeVector k ∈ closedBall c r)
    (hl : x - latticeVector l ∈ closedBall c r) : k = l := by
  have k' : ‖x - latticeVector k - c‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hk
  have l' : ‖x - latticeVector l - c‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hl
  have eq : latticeVector k - latticeVector l =
      (x - latticeVector l - c) - (x - latticeVector k - c) := by abel
  have le : ‖latticeVector k - latticeVector l‖ ≤ r + r := by
    rw [eq]
    exact (norm_sub_le _ _).trans (add_le_add l' k')
  funext i
  have H : |(k i : ℝ) - (l i : ℝ)| < 1 :=
    (norm_le_pi_norm (latticeVector k - latticeVector l) i).trans_lt (le.trans_lt (by linarith))
  have lo : (-1 : ℤ) < k i-l i := by exact_mod_cast (abs_lt.mp H).1
  have hi : k i-l i < (1 : ℤ) := by exact_mod_cast (abs_lt.mp H).2
  omega

theorem periodize_chart_readback (F : P × Coord → V) {c : Coord} {r : ℝ} (small : r < 1/2)
    (zero : ∀ p x, x ∉ closedBall c r → F (p,x)=0)
    (p : P) (x : Coord) (k : Lattice) (inChart : x - latticeVector k ∈ closedBall c r) :
    periodize F (p,x)=F (p,x-latticeVector k) := by
  apply finsum_eq_single
  intro l hl
  exact zero p _ (fun h => hl (lattice_translate_unique small h inChart))

theorem masked_local_field_is_smooth (F : P × Coord → V) {c : Coord}
    (b : ContDiffBump c) (O : Set (P×Coord)) (o : IsOpen O)
    (collar : ∀ p x, x ∈ closedBall c b.rOut → (p,x) ∈ O)
    (reg : ContDiffOn ℝ ∞ F O) :
    ContDiff ℝ ∞ (fun x => b x.2 • F x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x.2 ∈ closedBall c b.rOut
  · exact ((b.contDiff.comp contDiff_snd).contDiffAt).smul (reg.contDiffAt (o.mem_nhds (collar _ _ h)))
  · have H : {y : P × Coord | y.2 ∉ closedBall c b.rOut} ∈ 𝓝 x :=
      continuous_snd.continuousAt.preimage_mem_nhds (isClosed_closedBall.isOpen_compl.mem_nhds h)
    apply (contDiffAt_const (c := (0:V))).congr_of_eventuallyEq
    filter_upwards [H] with y hy
    have e : b y.2 = 0 := by
      by_contra he
      apply hy (ball_subset_closedBall ?_)
      rwa [← b.support_eq]
    simp [e]

theorem periodized_masked_local_field (F : P × Coord → V) {c : Coord}
    (b : ContDiffBump c) (small : b.rOut < 1/2) (O : Set (P×Coord)) (o : IsOpen O)
    (collar : ∀ p x, x ∈ closedBall c b.rOut → (p,x) ∈ O)
    (reg : ContDiffOn ℝ ∞ F O) :
    let F₀ := fun x : P × Coord => b x.2 • F x
    let U := periodize F₀
    ContDiff ℝ ∞ U ∧
    (∀ j p x, U (p,x + latticeVector j) = U (p,x)) ∧
    (∀ p x k, x - latticeVector k ∈ closedBall c b.rOut → U (p,x) = F₀ (p,x - latticeVector k)) ∧
    (∀ p x, x ∉ translates c b.rOut → U (p,x)=0) := by
  intro F₀ U
  have z (p : P) (x : Coord) (h : x ∉ closedBall c b.rOut) : F₀ (p,x) = 0 := by
    have e : b x = 0 := by
      by_contra he
      apply h (ball_subset_closedBall ?_)
      rwa [← b.support_eq]
    simp [F₀,e]
  exact ⟨periodize_smooth F₀ _ _ (masked_local_field_is_smooth F b O o collar reg) z,
    periodize_periodic F₀, fun p x k h => periodize_chart_readback F₀ small z p x k h,
    periodize_zero_exterior F₀ _ _ z⟩

#print axioms translates_isClosed
#print axioms periodize_periodic
#print axioms periodize_smooth
#print axioms lattice_translate_unique
#print axioms periodized_masked_local_field

end
end RingMask
end SAQG.Sections.Gravity.Smooth9
