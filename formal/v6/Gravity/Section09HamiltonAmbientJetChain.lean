import Gravity.Section09HamiltonCompactObservations
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Classical derivative observations are jointly continuous on ambient
compact sets after a fixed smooth chart reconstruction. This is the
actual Fréchet-tensor chain rule, not only selected directional samples. -/
noncomputable section
open Set Filter Function
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SAQG.Sections.Gravity.Hamilton09
variable {B H F G : Type*} [TopologicalSpace B]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem original_joint_iterated_deriv_after_smooth_outer
    {K : Set H} (f : B→H→F) (g : F→G) (hg : ContDiff ℝ ∞ g) (n : ℕ)
    (sf : ∀ (b : B) (q : K),ContDiffAt ℝ ∞ (f b) (q : H))
    (c : ∀ i≤n,Continuous (fun z : B×K=>iteratedFDeriv ℝ i (f z.1) (z.2 : H))) :
    Continuous (fun z : B×K=>iteratedFDeriv ℝ n (g ∘ f z.1) (z.2 : H)) := by
  let v : Fin 0→H := fun i=>Fin.elim0 i
  have c0 : Continuous (fun z : B×K=>f z.1 z.2) := (continuous_eval_const v).comp (c 0 (Nat.zero_le n))
  have C (i : ℕ) : Continuous (fun z : B×K=>iteratedFDeriv ℝ i g (f z.1 z.2)) :=
    (hg.continuous_iteratedFDeriv (by simp)).comp c0
  have T : Continuous (fun z : B×K=>(ftaylorSeries ℝ g (f z.1 z.2)).taylorComp
      (ftaylorSeries ℝ (f z.1) (z.2 : H)) n) := by
    unfold FormalMultilinearSeries.taylorComp
    apply continuous_finsetSum
    intro a _
    have D : Continuous (fun z : B×K=>
        fun i : Fin a.length=>iteratedFDeriv ℝ (a.partSize i) (f z.1) (z.2 : H)) :=
      continuous_pi (fun i=>c (a.partSize i) (a.partSize_le i))
    have O := (a.compAlongOrderedFinpartitionL ℝ H F G).continuous.comp (C a.length)
    exact continuous_eval.comp (O.prodMk D)
  convert T using 1
  funext z
  exact iteratedFDeriv_comp hg.contDiffAt (sf z.1 z.2) (by simp)

theorem original_joint_iterated_deriv_product
    {K : Set H} (f : B→H→F) (g : B→H→G) (n : ℕ)
    (sf : ∀ (b : B) (q : K),ContDiffAt ℝ ∞ (f b) (q : H))
    (sg : ∀ (b : B) (q : K),ContDiffAt ℝ ∞ (g b) (q : H))
    (u : Continuous (fun z : B×K=>iteratedFDeriv ℝ n (f z.1) (z.2 : H)))
    (v : Continuous (fun z : B×K=>iteratedFDeriv ℝ n (g z.1) (z.2 : H))) :
    Continuous (fun z : B×K=>iteratedFDeriv ℝ n (fun q=>(f z.1 q,g z.1 q)) (z.2 : H)) := by
  have h := (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin n=>H) F G).continuous.comp (u.prodMk v)
  convert h using 1
  funext z
  exact iteratedFDeriv_prodMk (sf z.1 z.2) (sg z.1 z.2) (by simp)

theorem original_joint_iterated_deriv_add
    {K : Set H} (f g : B→H→F) (n : ℕ)
    (sf : ∀ (b : B) (q : K),ContDiffAt ℝ ∞ (f b) (q : H))
    (sg : ∀ (b : B) (q : K),ContDiffAt ℝ ∞ (g b) (q : H))
    (u : Continuous (fun z : B×K=>iteratedFDeriv ℝ n (f z.1) (z.2 : H)))
    (v : Continuous (fun z : B×K=>iteratedFDeriv ℝ n (g z.1) (z.2 : H))) :
    Continuous (fun z : B×K=>iteratedFDeriv ℝ n (fun q=>f z.1 q+g z.1 q) (z.2 : H)) := by
  convert u.add v using 1
  funext z
  exact iteratedFDeriv_add_apply (i:=n) ((sf z.1 z.2).of_le (by simp)) ((sg z.1 z.2).of_le (by simp))

#print axioms original_joint_iterated_deriv_after_smooth_outer
#print axioms original_joint_iterated_deriv_product
#print axioms original_joint_iterated_deriv_add
end SAQG.Sections.Gravity.Hamilton09
