import Foundation.WessZuminoSU3Trivialization
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-! A finite family of genuinely differentiable 3-simplex maps
has a common avoided point under the SU(3) last-column projection.
The four real horizontal coordinates already suffice: every
projected 3-simplex has Hausdorff dimension at most 3, whereas
a whole 4-ball lifts to the unit sphere. No topology of SU(3) or
smooth-cycle comparison is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino ENNReal
namespace SAQG.Foundation.WessZumino

abbrev Real4 := Fin 4 → ℝ
abbrev Real3 := Fin 3 → ℝ

def su3Barycentric3 (y : Real3) : Real4 :=
  ![y 0,y 1,y 2,1-(y 0+y 1+y 2)]

def su3Simplex3Weights : Set Real4 :=
  Set.range (fun x : Convexity.StdSimplex ℝ (Fin 4) => (x.weights : Real4))

def su3Simplex3Domain : Set Real3 := su3Barycentric3 ⁻¹' su3Simplex3Weights

theorem su3Barycentric3_differentiable : Differentiable ℝ su3Barycentric3 := by
  have h (i : Fin 3) : Differentiable ℝ (fun y : Real3 => y i) :=
    (ContinuousLinearMap.proj i : Real3 →L[ℝ] ℝ).differentiable
  apply differentiable_pi.2
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact (differentiable_const (1 : ℝ) : Differentiable ℝ (fun _ : Real3 => (1 : ℝ))).sub
      (((h 0).add (h 1)).add (h 2))

theorem su3Simplex3Weights_in_image (x : Real4) (hx : x ∈ su3Simplex3Weights) :
    x ∈ su3Barycentric3 '' su3Simplex3Domain := by
  let y : Real3 := ![x 0,x 1,x 2]
  have hsum : x 0+x 1+x 2+x 3 = 1 := by
    obtain ⟨p,rfl⟩ := hx
    have hh : (∑ i : Fin 4, p.weights i) = 1 := p.total_of_fintype
    rw [Fin.sum_univ_four] at hh
    linarith
  have he : su3Barycentric3 y = x := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change 1-(x 0+x 1+x 2) = x 3
      linarith
  exact ⟨y, show su3Barycentric3 y ∈ su3Simplex3Weights from he.symm ▸ hx,he⟩

def su3Horizontal4 (v : SU3Column) : Real4 :=
  ![(v 0).re,(v 0).im,(v 1).re,(v 1).im]

noncomputable def su3Horizontal4CLM : SU3Column →L[ℝ] Real4 :=
  ContinuousLinearMap.pi ![
    Complex.reCLM.comp (ContinuousLinearMap.proj 0),
    Complex.imCLM.comp (ContinuousLinearMap.proj 0),
    Complex.reCLM.comp (ContinuousLinearMap.proj 1),
    Complex.imCLM.comp (ContinuousLinearMap.proj 1)]

theorem su3Horizontal4_differentiable : Differentiable ℝ su3Horizontal4 := by
  have h (i : Fin 3) : Differentiable ℝ (fun v : SU3Column => v i) :=
    (ContinuousLinearMap.proj i : SU3Column →L[ℝ] ℂ).differentiable
  apply differentiable_pi.2
  intro i
  fin_cases i
  · exact Complex.reCLM.differentiable.comp (h 0)
  · exact Complex.imCLM.differentiable.comp (h 0)
  · exact Complex.reCLM.differentiable.comp (h 1)
  · exact Complex.imCLM.differentiable.comp (h 1)

noncomputable def su3HorizontalLift (p : Real4) : SU3Column :=
  ![⟨p 0,p 1⟩,⟨p 2,p 3⟩,
    ((Real.sqrt (1-(p 0)^2-(p 1)^2-(p 2)^2-(p 3)^2) : ℝ) : ℂ)]

theorem su3HorizontalLift_projects (p : Real4) :
    su3Horizontal4 (su3HorizontalLift p) = p := by
  funext i
  fin_cases i <;> rfl

theorem su3HorizontalLift_unit (p : Real4) (hp : p ∈ Metric.ball (0 : Real4) (1/4)) :
    IsSU3UnitColumn (su3HorizontalLift p) ∧ 0 < (su3HorizontalLift p 2).re := by
  have hpN : ‖p‖ < (1/4:ℝ) := by simpa [Metric.mem_ball,dist_zero_right] using hp
  have hS (i : Fin 4) : (p i)^2 < (1/4:ℝ)^2 := by
    have ha : |p i| < (1/4:ℝ) := by simpa [Real.norm_eq_abs] using
      (norm_le_pi_norm p i).trans_lt hpN
    have hh := abs_lt.mp ha
    have hx : 0 < ((1/4:ℝ)-p i)*((1/4:ℝ)+p i) := mul_pos (by linarith [hh.2]) (by linarith [hh.1])
    nlinarith
  have hpP : 0 < 1-(p 0)^2-(p 1)^2-(p 2)^2-(p 3)^2 :=
    by linarith [hS 0,hS 1,hS 2,hS 3]
  constructor
  · change ‖Complex.mk (p 0) (p 1)‖^2 + ‖Complex.mk (p 2) (p 3)‖^2 +
      ‖((Real.sqrt (1-(p 0)^2-(p 1)^2-(p 2)^2-(p 3)^2) : ℝ) : ℂ)‖^2 = 1
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt hpP.le, Complex.normSq_apply,Complex.normSq_apply]
    change p 0*p 0+p 1*p 1+(p 2*p 2+p 3*p 3)+(1-(p 0)^2-(p 1)^2-(p 2)^2-(p 3)^2) = 1
    ring
  · exact Real.sqrt_pos.2 hpP

/-- Applies to the ambient differentiable representatives of a finite
smooth singular chain. It does not need the face cancellation yet. -/
theorem su3Simplex3_family_avoids_pole {ι : Type*} [Fintype ι]
    (F : ι → Real4 → Mat3)
    (hF : ∀ i, DifferentiableOn ℝ (F i) su3Simplex3Weights) :
    ∃ v : SU3Column, IsSU3UnitColumn v ∧ 0 < (v 2).re ∧
      ∀ i (x : Convexity.StdSimplex ℝ (Fin 4)),
        su3LastColumn (F i (fun j => x.weights j)) ≠ v := by
  let g : ι → Real3 → Real4 :=
    fun i y => su3Horizontal4 (su3LastColumn (F i (su3Barycentric3 y)))
  let Y : Set Real4 := ⋃ i, g i '' su3Simplex3Domain
  have hg (i : ι) : DifferentiableOn ℝ (g i) su3Simplex3Domain :=
    su3Horizontal4_differentiable.comp_differentiableOn
      (su3LastColumnCLM.differentiable.comp_differentiableOn
        ((hF i).comp su3Barycentric3_differentiable.differentiableOn (fun _ h => h)))
  have hDim (i : ι) : dimH (g i '' su3Simplex3Domain) ≤ (3:ℝ≥0∞) := by
    calc
      dimH (g i '' su3Simplex3Domain) ≤ dimH su3Simplex3Domain := (hg i).dimH_image_le
      _ ≤ dimH (Set.univ : Set Real3) := dimH_mono (subset_univ _)
      _ = 3 := Real.dimH_univ_pi_fin 3
  have hY : dimH Y ≤ (3:ℝ≥0∞) := by
    change dimH (⋃ i, g i '' su3Simplex3Domain) ≤ (3 : ℝ≥0∞)
    rw [dimH_iUnion]
    exact iSup_le hDim
  have he : ∃ p ∈ Metric.ball (0 : Real4) (1/4), p ∉ Y := by
    by_contra! h
    have hsub : Metric.ball (0 : Real4) (1/4) ⊆ Y := h
    have hh := (dimH_mono hsub).trans hY
    rw [Real.dimH_ball_pi_fin (0 : Real4) (show 0 < (1/4:ℝ) by norm_num)] at hh
    norm_num at hh
  obtain ⟨p,hp,hn⟩ := he
  obtain ⟨hV,hpos⟩ := su3HorizontalLift_unit p hp
  refine ⟨su3HorizontalLift p,hV,hpos,?_⟩
  intro i x he
  have hx : (fun j => x.weights j) ∈ su3Simplex3Weights := ⟨x,rfl⟩
  obtain ⟨y,hy,heq⟩ := su3Simplex3Weights_in_image _ hx
  apply hn
  apply Set.mem_iUnion_of_mem i
  refine ⟨y,hy,?_⟩
  change su3Horizontal4 (su3LastColumn (F i (su3Barycentric3 y))) = p
  rw [heq,he,su3HorizontalLift_projects]

end SAQG.Foundation.WessZumino
