import Smooth9Joint

/-! §9. The full metric input is pulled back by the constructed inverse and
then fed into the native metric plus mark correction. This bounds the actual
projected displacement with one coordinate high grade, not an assumed Cᵏ
bound on the inverse. The reference material coefficients are still fixed. -/
noncomputable section
open Function Filter UnitAddTorus Finset Set Matrix
open scoped BigOperators Topology ContDiff NNReal Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Smooth9
open SAQG.Sections.Gravity.MaterialNash SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option linter.unusedSectionVars false
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark
local notation "D" => originalMaterialSpacetimeDirections
local notation "E" => originalMaterialSpacetimeDual
local notation "I" => Fin 4
local notation "T" => Torus I
local notation "X" => Plane I

def costAt (c : Spacetime ≃L[ℝ] X) (u : I → C(T,ℂ)) (h : I → I → C(T,ℂ))
    (B : ℕ → ℝ) (n : ℕ) (i j : I) :=
  (∑ a, ∑ b, pullCost (d:=3) n (B n) (coverE c a) (coverE c b) (coverD c i) (coverD c j) *
   (torusGrade n (h a b) + torusGrade 0 (h a b) * torusVectorBudget u (1+n))) * ‖cover c‖^n

def costAll (c : Spacetime ≃L[ℝ] X) (u : I → C(T,ℂ)) (h : I → I → C(T,ℂ))
    (B : ℕ → ℝ) (k : ℕ) :=
  ∑ n ∈ Finset.range (k+4), ∑ i, ∑ j, costAt c u h B n i j

private theorem sum_bound (F : ℕ → I → I → ℝ) (pos : ∀ n i j, 0 ≤ F n i j) (k : ℕ)
    (i j : I) (n : ℕ) (hn : n ≤ k+3) :
    F n i j ≤ ∑ a ∈ Finset.range (k+4), ∑ b, ∑ d, F a b d := by
  calc
    F n i j ≤ ∑ d, F n i d := single_le_sum (fun d _=>pos n i d) (mem_univ j)
    _ ≤ ∑ b, ∑ d, F n b d := single_le_sum (fun b _=>sum_nonneg (fun d _=>pos n b d)) (mem_univ i)
    _ ≤ _ := single_le_sum (fun a _=>sum_nonneg (fun b _=>sum_nonneg (fun d _=>pos a b d)))
      (mem_range.mpr (show n < k+4 by omega))

theorem native_displacement_one_high_grade
    (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (p : ChartParameters) (N : MovingInput→Fin 9→Tangent)
    (ell : MovingInput→L[ℝ]ℝ) (η : MovingInput→ℝ) {O K : Set MovingInput}
    (hO : IsOpen O) (hK : IsCompact K) (sub : K⊆O)
    (data : ∀ q∈O,OriginalNativeAxialCollarData p D N q)
    (hm : ∀ q∈O,ContDiffAt ℝ ∞ (movingActualMark p) (q,D 3))
    (rank : ∀ q∈O,actualTameNativeAxialDet p (fun x => (x,D 3)) (D 3)
      (fun _ => D 0) (fun _ => D 2) q ≠ 0)
    (hη : ContDiffOn ℝ ∞ η O) (k : ℕ) (r : ℝ≥0) (hr : r < 1) :
    ∃ L≥0, ∃ B : ℕ → ℝ, (∀ n, 1 ≤ B n) ∧
      ∀ (u : P → I → C(T,ℂ)), FamilySmooth (d:=3) u → FirstGradeSmall (d:=3) u →
      ∀ a, (∀ i, 2*Real.pi*torusGrade 1 (u a i) ≤ (r:ℝ)) →
      ∀ (h : I → I → C(T,ℂ)), (∀ i j, TorusRapid (h i j)) →
      ∀ (c : Spacetime ≃L[ℝ] X) (m : MovingInput → ℝ), ContDiffOn ℝ ∞ m O →
      ∀ M≥0, (∀ x∈K, ∀ n≤k+3, ‖iteratedFDeriv ℝ n m x‖ ≤ M) →
      let H := actualMaterialTensorPullback (nativeMap c (back (d:=3) u a)) D E
        (tensorLift h ∘ cover c)
      ∀ x∈K, ∀ j≤k,
      ‖iteratedFDeriv ℝ j (fun y=>η y * ell (registeredW p N H m y)) x‖ ≤
        L * (M + costAll c (u a) h B k) := by
  obtain ⟨L,l0,Y⟩ := registeredW_Ck p N ell η hO hK sub data hm rank hη k
  choose B b1 Hn using fun n => native_inverse_pullback_bound P n r hr
  refine ⟨L,l0,B,b1,?_⟩
  intro u su low a b h R c m ms M m0 Q H
  have bound (n : ℕ) (i j : I) (x : MovingInput) :
      ‖iteratedFDeriv ℝ n (fun y=>H y i j) x‖ ≤ costAt c (u a) h B n i j :=
    Hn n u su low a b h R c i j x
  have pos (n : ℕ) (i j : I) : 0 ≤ costAt c (u a) h B n i j :=
    (norm_nonneg _).trans (bound n i j 0)
  have all : 0 ≤ costAll c (u a) h B k :=
    sum_nonneg fun n _=>sum_nonneg fun i _=>sum_nonneg fun j _=>pos n i j
  have g := (chart_inverse su (small_displacement su low) a c).2.1
  have nat : ContDiff ℝ ∞ (nativeMap c (back (d:=3) u a)) :=
    (g.comp contDiff_fst).prodMk contDiff_snd
  have sH (q : MovingInput) (_ : q∈O) : MaterialSmoothRows H q :=
    original_actual_material_pullback_smooth_at (nativeMap c (back (d:=3) u a)) D E (tensorLift h ∘ cover c) q nat.contDiffAt
      (fun i j => ((realLift_smooth (d:=3) (R i j)).comp (cover c).contDiff).contDiffAt)
  apply Y H m sH ms _ (add_nonneg m0 all)
  intro x hx ij n hn
  cases ij with
  | none => exact (Q x hx n hn).trans (le_add_of_nonneg_right all)
  | some ij =>
    exact (bound n ij.1 ij.2 x).trans ((sum_bound _ pos k ij.1 ij.2 n hn).trans
      (le_add_of_nonneg_left m0))

end SAQG.Sections.Gravity.Smooth9
#print axioms SAQG.Sections.Gravity.Smooth9.native_displacement_one_high_grade
