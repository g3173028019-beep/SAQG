import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! Real closed-window coordinates for the physical Abel integral:
a zero endpoint extension, and controlled inverse readback from a
uniformly positive actual branch slope. -/
namespace SAQG.Release.AbelClosedSourceChart
open Set
open scoped NNReal
noncomputable section

def sourceClamp (A B x : ℝ) : ℝ := min B (max A x)

theorem sourceClamp_mem (A B : ℝ) (hAB : A≤B) (x : ℝ) :
    sourceClamp A B x∈Icc A B :=
  ⟨le_min hAB (le_max_left _ _),min_le_left _ _⟩

theorem sourceClamp_lipschitz (A B : ℝ) : LipschitzWith 1 (sourceClamp A B) := by
  unfold sourceClamp
  exact LipschitzWith.const_min (LipschitzWith.const_max LipschitzWith.id A) B

/-- Extension by the true zero endpoints; no derivative assumed at
the endpoints, so it applies to the triangular exposure weight. -/
theorem extension_zero_lipschitz (A B : ℝ) (hAB : A≤B) (f : ℝ→ℝ) (K : ℝ≥0)
    (hK : LipschitzOnWith K f (Icc A B)) (hA : f A=0) (hB : f B=0) :
    LipschitzWith K (fun x => f (sourceClamp A B x)) ∧
      (∀ x∈Icc A B, f (sourceClamp A B x)=f x) ∧
      ∀ x∉Icc A B, f (sourceClamp A B x)=0 := by
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have h₁ := hK.dist_le_mul _ (sourceClamp_mem A B hAB x) _ (sourceClamp_mem A B hAB y)
    have h₂ := (sourceClamp_lipschitz A B).dist_le_mul x y
    simp only [NNReal.coe_one,one_mul] at h₂
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ K.coe_nonneg)
  · refine ⟨?_,?_⟩
    · intro x hx
      unfold sourceClamp
      rw [max_eq_right hx.1,min_eq_right hx.2]
    · intro x hx
      unfold sourceClamp
      by_cases hl : x<A
      · rw [max_eq_left hl.le,min_eq_right hAB,hA]
      · have hr : B<x := lt_of_not_ge (fun hh => hx ⟨le_of_not_gt hl,hh⟩)
        rw [max_eq_right (le_of_not_gt hl),min_eq_left hr.le,hB]

/-- On the closed loading interval an actual derivative lower bound
controls the inverse on its exact image, including both endpoints. -/
theorem inverse_lipschitz_on_exact_image (A B d : ℝ) (hd : 0<d)
    (g inv : ℝ→ℝ) (slope : ℝ→ℝ) (hg : ContinuousOn g (Icc A B))
    (hD : ∀ x∈Ioo A B, HasDerivAt g (slope x) x)
    (hSlope : ∀ x∈Ioo A B, d≤slope x)
    (hInv : ∀ x∈Icc A B, inv (g x)=x) :
    LipschitzOnWith ⟨d⁻¹,(inv_pos.2 hd).le⟩ inv (g '' Icc A B) := by
  let f := fun x => g x-d*x
  have hA : ContinuousOn f (Icc A B) := hg.sub ((continuous_const.mul continuous_id).continuousOn)
  have hDf (x : ℝ) (hx : x∈interior (Icc A B)) : HasDerivAt f (slope x-d) x := by
    rw [interior_Icc] at hx
    have H := (hD x hx).sub ((hasDerivAt_id x).const_mul d)
    change HasDerivAt (fun y => g y-d*id y) (slope x-d*1) x at H
    simpa only [f,mul_one,id_eq] using H
  have hMono : MonotoneOn f (Icc A B) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc A B) hA
    · intro x hx
      exact (hDf x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hDf x hx).deriv]
      have ht : x∈Ioo A B := by rwa [interior_Icc] at hx
      exact sub_nonneg.2 (hSlope x ht)
  have hB (x y : ℝ) (hx : x∈Icc A B) (hy : y∈Icc A B) (hxy : x≤y) :
      dist x y≤d⁻¹*dist (g x) (g y) := by
    have hf := hMono hx hy hxy
    have hi : d*(y-x)≤g y-g x := by
      change g x-d*x≤g y-d*y at hf
      linarith
    have hj : 0≤g y-g x := (mul_nonneg hd.le (sub_nonneg.2 hxy)).trans hi
    simp only [Real.dist_eq]
    rw [abs_sub_comm x y,abs_sub_comm (g x) (g y),abs_of_nonneg (sub_nonneg.2 hxy),
      abs_of_nonneg hj,← div_eq_inv_mul]
    exact (le_div_iff₀ hd).2 (by simpa only [mul_comm] using hi)
  apply LipschitzOnWith.of_dist_le_mul
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [hInv x hx,hInv y hy]
  change dist x y≤d⁻¹*dist (g x) (g y)
  obtain hxy|hyx := le_total x y
  · exact hB x y hx hy hxy
  · simpa only [dist_comm] using hB y x hy hx hyx

#print axioms sourceClamp_lipschitz
#print axioms extension_zero_lipschitz
#print axioms inverse_lipschitz_on_exact_image
end
end SAQG.Release.AbelClosedSourceChart
