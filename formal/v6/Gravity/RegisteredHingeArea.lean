import Gravity.FlatDevelopedJet
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The area input kept separate from angle jets. The registered spacelike
hinge uses the three actual signed squared edge lengths. On a strict Gram
branch its normalized area is smooth, and physical area and each bounded
weighted variation jet inherit exactly two powers of the mesh scale. -/
namespace SAQG.Sections.Gravity.RegisteredHingeArea
open Set MeasureTheory AffineStar FlatDevelopedJet GeodesicRescaled GeodesicScaleTaylor
open scoped Topology ContDiff
noncomputable section

def gramDet (d : Fin 3 → ℝ) : ℝ :=
  d 0*d 1-((d 0+d 1-d 2)/2)^2

def triangleArea (d : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (gramDet d)/2

/-- Intrinsic polarized Gram determinant of the actual shared hinge. -/
theorem gram_of_vectors (x y : Coord) :
    gramDet ![lorentz x x,lorentz y y,lorentz (y-x) (y-x)] =
      lorentz x x*lorentz y y-(lorentz x y)^2 := by
  unfold gramDet lorentz d4
  simp [Pi.sub_apply]
  ring

theorem reference_hinge_gram :
    gramDet ![lorentz hU hU,lorentz hV hV,lorentz (hV-hU) (hV-hU)] = 991/2500 := by
  rw [gram_of_vectors]
  exact hinge_gram.2.2.2

theorem triangleArea_scale (a : ℝ) (d : Fin 3 → ℝ) :
    triangleArea (fun i => a^2*d i)=a^2*triangleArea d := by
  have h : gramDet (fun i => a^2*d i)=(a^2)^2*gramDet d := by unfold gramDet; ring
  unfold triangleArea
  rw [h, Real.sqrt_mul (sq_nonneg (a^2)), Real.sqrt_sq_eq_abs, abs_of_nonneg (sq_nonneg a)]
  ring

abbrev ShapeControl := ℝ × ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def actualNormalizedSides (U : Fin 3 → UniformChart ShapeControl E) (p : ShapeControl) :
    Fin 3 → ℝ := fun i => (U i).normalizedEnergy p

def actualPhysicalSides (U : Fin 3 → UniformChart ShapeControl E) (p : ShapeControl) :
    Fin 3 → ℝ := fun i => (U i).physicalEnergy p

theorem actual_hinge_area_scaling (U : Fin 3 → UniformChart ShapeControl E) (p : ShapeControl)
    (hs : ∀ i, (U i).scale p=p.1) :
    triangleArea (actualPhysicalSides U p) = p.1^2*triangleArea (actualNormalizedSides U p) := by
  rw [show actualPhysicalSides U p = fun i => p.1^2*actualNormalizedSides U p i from by
    funext i
    unfold actualPhysicalSides actualNormalizedSides
    rw [(U i).physicalEnergy_eq_scaled,hs i]]
  exact triangleArea_scale _ _

def areaWeight (U : Fin 3 → UniformChart ShapeControl E) (w : ShapeControl → ℝ)
    (p : ShapeControl) : ℝ := w p*triangleArea (actualNormalizedSides U p)

def scaledAreaWeight (U : Fin 3 → UniformChart ShapeControl E) (w : ShapeControl → ℝ)
    (p : ShapeControl) : ℝ := p.1^2*areaWeight U w p

theorem areaWeight_C3 (U : Fin 3 → UniformChart ShapeControl E) (w : ShapeControl → ℝ)
    (hU : ∀ i, ContDiff ℝ 3 (U i).normalizedEnergy) (hw : ContDiff ℝ 3 w)
    (hpos : ∀ p, 0<gramDet (actualNormalizedSides U p)) :
    ContDiff ℝ 3 (areaWeight U w) := by
  unfold areaWeight triangleArea
  have hGram : ContDiff ℝ 3 (fun p => gramDet (actualNormalizedSides U p)) := by
    unfold gramDet actualNormalizedSides
    exact ((hU 0).mul (hU 1)).sub ((((hU 0).add (hU 1)).sub (hU 2)).div_const 2 |>.pow 2)
  exact hw.mul ((hGram.sqrt fun p => (hpos p).ne').div_const 2)

/-- This is a uniform factor a² for each weighted area jet on the compact
admissible shape/variation controls, not a third-derivative bound for the
complete action. The connection between these three sides and each
registered geometric hinge remains essential. -/
theorem weighted_area_jet_bound (U : Fin 3 → UniformChart ShapeControl E)
    (w : ShapeControl → ℝ) (hU : ∀ i, ContDiff ℝ 3 (U i).normalizedEnergy)
    (hw : ContDiff ℝ 3 w) (hpos : ∀ p, 0<gramDet (actualNormalizedSides U p))
    {K : Set ShapeControl} (hK : IsCompact K) (j : ℕ) (hj : j≤3) :
    ∃ C : ℝ, 0≤C ∧ ∀ p∈K, |iteratedDeriv j (fun t => scaledAreaWeight U w (p.1,t)) p.2| ≤ C*p.1^2 := by
  have H : ContDiff ℝ j (areaWeight U w) := (areaWeight_C3 U w hU hw hpos).of_le (by exact_mod_cast hj)
  have hV : Continuous (variationJet (areaWeight U w) j) :=
    (variationJet_contDiff _ j 0 (by simpa using H)).continuous
  obtain ⟨M,hM⟩ := hK.bddAbove_image hV.norm.continuousOn
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro p hp
  change |iteratedDeriv j (fun t => p.1^2*areaWeight U w (p.1,t)) p.2|≤_
  rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (sq_nonneg p.1)]
  have h : |variationJet (areaWeight U w) j p|≤M := hM (mem_image_of_mem _ hp)
  calc
    _ ≤ p.1^2*max M 0 :=
      mul_le_mul_of_nonneg_left (h.trans (le_max_left _ _)) (sq_nonneg _)
    _ = _ := mul_comm _ _

end
end SAQG.Sections.Gravity.RegisteredHingeArea
