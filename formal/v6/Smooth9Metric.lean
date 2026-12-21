import Smooth9Pullback
import Gravity.MaterialActualTameCoordinatePullback

/-! §9. Assemble the exact archived coordinate pullback for a variable,
constructed inverse. The parameter, torus and tensor are varied jointly.
The base spatial estimates have the required one-high-norm shape. -/
noncomputable section
open Function UnitAddTorus Finset
open scoped BigOperators Topology ContDiff NNReal
namespace SAQG.Sections.Gravity.Smooth9
open SAQG.Sections.Gravity.MaterialNash SAQG.Sections.Gravity.MaterialGramConnection
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
local notation "I" => Fin 4
local notation "T" => Torus I
local notation "X" => Plane I

def tensorLift (h : I → I → C(T,ℂ)) (x : X) : MaterialSmallMatrix :=
  Matrix.of fun a b => realLift (h a b) x

theorem jac_family_smooth {u : P → I → C(T,ℂ)} (su : FamilySmooth (d:=3) u)
    (lo : Small (displacement (d:=3) u)) (e : X →L[ℝ] ℝ) (v : X) :
    ContDiff ℝ ∞ (fun z : P × X => jac (back (d:=3) u z.1) e v z.2) := by
  have S := back_smooth su lo
  have t : ContDiff ℝ ∞ (uncurry (fun z : P × X => back (d:=3) u z.1)) :=
    S.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact e.contDiff.comp (t.fderiv_apply contDiff_snd contDiff_const (by simp))

theorem actual_inverse_pullback_smooth {u : P → I → C(T,ℂ)} (su : FamilySmooth (d:=3) u)
    (lo : FirstGradeSmall (d:=3) u) (d : I → X) (e : I → X →L[ℝ] ℝ)
    (h : P → I → I → C(T,ℂ))
    (sh : ∀ a b, ContDiff ℝ ∞ (fun z : P × X => torusLift (h z.1 a b) z.2))
    (i j : I) :
    ContDiff ℝ ∞ (fun z : P × X => actualMaterialTensorPullback (back (d:=3) u z.1)
      d e (tensorLift (h z.1)) z.2 i j) := by
  have L := small_displacement su lo
  have S := back_smooth su L
  unfold actualMaterialTensorPullback
  simp only [Matrix.of_apply]
  apply ContDiff.sum
  intro a _
  apply ContDiff.sum
  intro b _
  exact ((jac_family_smooth su L (e a) (d i)).mul (jac_family_smooth su L (e b) (d j))).mul
    (Complex.reCLM.contDiff.comp ((sh a b).comp (contDiff_fst.prodMk S)))

theorem actual_inverse_pullback_one_high_grade
    (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (n : ℕ) (r : ℝ≥0) (hr : r < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (u : P → I → C(T,ℂ)), FamilySmooth (d:=3) u →
      FirstGradeSmall (d:=3) u → ∀ p, (∀ i, 2*Real.pi*torusGrade 1 (u p i) ≤ (r:ℝ)) →
      ∀ (h : I → I → C(T,ℂ)), (∀ a b, TorusRapid (h a b)) →
      ∀ (d : I → X) (e : I → X →L[ℝ] ℝ) (i j : I) (x : X),
      ‖iteratedFDeriv ℝ n (fun y => actualMaterialTensorPullback (back (d:=3) u p)
        d e (tensorLift h) y i j) x‖ ≤
      ∑ a, ∑ b, pullCost (d:=3) n B (e a) (e b) (d i) (d j) *
        (torusGrade n (h a b) + torusGrade 0 (h a b) * torusVectorBudget (u p) (1+n)) := by
  obtain ⟨B,b1,H⟩ := component_one_high_grade (d:=3) P n r hr
  refine ⟨B,b1,?_⟩
  intro u su low p b h R d e i j x
  have L := small_displacement su low
  let g := back (d:=3) u p
  have sg : ContDiff ℝ ∞ g := (back_smooth su L).comp (contDiff_const.prodMk contDiff_id)
  let f := fun a k => component (d:=3) g (e a) (e k) (d i) (d j) (h a k)
  have sf (a k : I) : ContDiff ℝ ∞ (f a k) := component_smooth sg _ _ _ _ _ (R a k)
  have sa (a : I) : ContDiff ℝ ∞ (∑ k, f a k) := by
    rw [show (∑ k, f a k) = fun y => ∑ k, f a k y by funext; rw [Finset.sum_apply]]
    exact ContDiff.sum (fun k _ => sf a k)
  have E : (fun y => actualMaterialTensorPullback g d e (tensorLift h) y i j) =
      ∑ a, ∑ k, f a k := by
    funext y
    simp only [actualMaterialTensorPullback,Matrix.of_apply,Finset.sum_apply]
    rfl
  rw [E,iteratedFDeriv_sum_apply (fun a _ => ((sa a).of_le (by simp)).contDiffAt)]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro a _
  rw [iteratedFDeriv_sum_apply (fun k _ => ((sf a k).of_le (by simp)).contDiffAt)]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun k _ => H u su L p b _ (R a k) _ _ _ _ _

end SAQG.Sections.Gravity.Smooth9
#print axioms SAQG.Sections.Gravity.Smooth9.actual_inverse_pullback_smooth
#print axioms SAQG.Sections.Gravity.Smooth9.actual_inverse_pullback_one_high_grade
