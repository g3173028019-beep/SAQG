import Smooth9Chart
import Gravity.MaterialActualAxialPhysicalChart

/-! §9. On a spacetime tensor (independent of the material
offsets), the pullback in the registered native directions reduces exactly
to the pullback on the four-dimensional cover. The chart norm is explicit.
No ambient seventeen-dimensional coordinate is declared a torus direction. -/
noncomputable section
open Function Filter UnitAddTorus Finset
open scoped BigOperators Topology ContDiff NNReal
namespace SAQG.Sections.Gravity.Smooth9
open SAQG.Sections.Gravity.MaterialNash SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
local notation "I" => Fin 4
local notation "T" => Torus I
local notation "X" => Plane I
local notation "D" => originalMaterialSpacetimeDirections
local notation "E" => originalMaterialSpacetimeDual

def cover (c : Spacetime ≃L[ℝ] X) : MovingInput →L[ℝ] X :=
  c.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ Spacetime FieldOffsets)

def coverD (c : Spacetime ≃L[ℝ] X) (i : I) : X := cover c (D i)
def coverE (c : Spacetime ≃L[ℝ] X) (a : I) : X →L[ℝ] ℝ :=
  (E a).comp ((ContinuousLinearMap.inl ℝ Spacetime FieldOffsets).comp c.symm.toContinuousLinearMap)

def nativeMap (c : Spacetime ≃L[ℝ] X) (g : X → X) :=
  actualAxialSpacetimeExtension (inChart c g)

theorem native_jacobian (c : Spacetime ≃L[ℝ] X) {g : X → X}
    (sg : ContDiff ℝ ∞ g) (q : MovingInput) (a i : I) :
    actualMaterialCoordinateJacobian (nativeMap c g) D E q a i =
      actualMaterialCoordinateJacobian g (coverD c) (coverE c) (cover c q) a i := by
  have h : (D i).2 = 0 := by fin_cases i <;> rfl
  have J := (c.symm.hasFDerivAt.comp q.1
    (((sg.differentiable (by simp) (c q.1)).hasFDerivAt).comp q.1 c.hasFDerivAt))
  unfold actualMaterialCoordinateJacobian nativeMap
  rw [original_actual_spacetime_extension_derivative _ _
    ((inChart_smooth c sg).differentiable (by simp) _),h,inChart,J.fderiv]
  rfl

theorem native_pullback_formula (c : Spacetime ≃L[ℝ] X) {g : X → X}
    (sg : ContDiff ℝ ∞ g) (h : X → MaterialSmallMatrix) :
    actualMaterialTensorPullback (nativeMap c g) D E (h ∘ cover c) =
      actualMaterialTensorPullback g (coverD c) (coverE c) h ∘ cover c := by
  have hv (q : MovingInput) : cover c (nativeMap c g q) = g (cover c q) :=
    c.apply_symm_apply _
  funext q
  ext i j
  simp only [actualMaterialTensorPullback,comp_apply,Matrix.of_apply,
    native_jacobian c sg,hv]

theorem native_inverse_readback {u : P → I → C(T,ℂ)} (su : FamilySmooth (d:=3) u)
    (lo : Small (displacement (d:=3) u)) (p : P) (c : Spacetime ≃L[ℝ] X)
    (h : MovingInput → MaterialSmallMatrix) :
    actualMaterialTensorPullback (nativeMap c (shiftedLift (u p))) D E
      (actualMaterialTensorPullback (nativeMap c (back (d:=3) u p)) D E h) = h := by
  obtain ⟨S,F,J,_⟩ := chart_inverse su lo p c
  have s := S.differentiable (by simp)
  have f := F.differentiable (by simp)
  funext q
  exact original_actual_material_inverse_pullbacks _ _ _ _ h q original_material_spacetime_frame_dual
    (((s _).comp q differentiableAt_fst).prodMk differentiableAt_snd)
    (((f _).comp _ differentiableAt_fst).prodMk differentiableAt_snd)
    (original_actual_spacetime_extension_respects_chart _ q (s q.1))
    (original_actual_spacetime_extension_inverse_germ _ _ q (Eventually.of_forall J))

theorem native_inverse_pullback_bound
    (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (n : ℕ) (r : ℝ≥0) (hr : r < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (u : P → I → C(T,ℂ)), FamilySmooth (d:=3) u →
      FirstGradeSmall (d:=3) u → ∀ p, (∀ i, 2*Real.pi*torusGrade 1 (u p i) ≤ (r:ℝ)) →
      ∀ (h : I → I → C(T,ℂ)), (∀ a b, TorusRapid (h a b)) →
      ∀ (c : Spacetime ≃L[ℝ] X) (i j : I) (q : MovingInput),
      ‖iteratedFDeriv ℝ n (fun y => actualMaterialTensorPullback (nativeMap c (back (d:=3) u p))
        D E (tensorLift h ∘ cover c) y i j) q‖ ≤
      (∑ a, ∑ b, pullCost (d:=3) n B (coverE c a) (coverE c b) (coverD c i) (coverD c j) *
        (torusGrade n (h a b) + torusGrade 0 (h a b) * torusVectorBudget (u p) (1+n))) *
        ‖cover c‖^n := by
  obtain ⟨B,b1,H⟩ := actual_inverse_pullback_one_high_grade P n r hr
  refine ⟨B,b1,?_⟩
  intro u su low p b h R c i j q
  let g := back (d:=3) u p
  have sg : ContDiff ℝ ∞ g := (back_smooth su (small_displacement su low)).comp
    (contDiff_const.prodMk contDiff_id)
  let v := fun y => actualMaterialTensorPullback g (coverD c) (coverE c) (tensorLift h) y i j
  have sv : ContDiff ℝ ∞ v := by
    unfold v actualMaterialTensorPullback
    simp only [Matrix.of_apply]
    apply ContDiff.sum
    intro a _
    apply ContDiff.sum
    intro k _
    exact component_smooth (d:=3) sg (coverE c a) (coverE c k) (coverD c i) (coverD c j) _ (R a k)
  rw [native_pullback_formula c sg]
  change ‖iteratedFDeriv ℝ n (v ∘ cover c) q‖ ≤ _
  rw [(cover c).iteratedFDeriv_comp_right sv q (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [prod_const,card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (H u su low p b h R _ _ i j (cover c q)) (by positivity)

end SAQG.Sections.Gravity.Smooth9
#print axioms SAQG.Sections.Gravity.Smooth9.native_pullback_formula
#print axioms SAQG.Sections.Gravity.Smooth9.native_inverse_readback
#print axioms SAQG.Sections.Gravity.Smooth9.native_inverse_pullback_bound
