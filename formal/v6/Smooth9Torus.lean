import Smooth9Inverse
import Gravity.MaterialNashTorusTameComposition

/-! §9. The inverse coordinate change on the normalized auxiliary torus.
Descend the inverse *displacement* (the inverse coordinate lift itself is
equivariant, not periodic). The smallness bound involves only first grades.
All joint smoothness assertions are about actual periodic families. -/
noncomputable section
open Function UnitAddTorus
open scoped BigOperators Topology ContDiff NNReal
namespace SAQG.Sections.Gravity.Smooth9
open SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
variable {d : ℕ}
local notation "I" => Fin (d+1)
local notation "T" => Torus I
local notation "X" => Plane I

def displacement (u : P → I → C(T,ℂ)) (z : P × X) : X :=
  fun i => (torusLift (u z.1 i) z.2).re

def FamilySmooth (u : P → I → C(T,ℂ)) : Prop :=
  ∀ i, ContDiff ℝ ∞ (fun z : P × X => torusLift (u z.1 i) z.2)

def FirstGradeSmall (u : P → I → C(T,ℂ)) : Prop :=
  ∀ p, ∃ r : ℝ≥0, r < 1 ∧ ∀ i, (2*Real.pi) * torusGrade 1 (u p i) ≤ (r:ℝ)

theorem smooth_displacement {u : P → I → C(T,ℂ)} (su : FamilySmooth u) :
    ContDiff ℝ ∞ (displacement u) :=
  contDiff_pi.mpr fun i => Complex.reCLM.contDiff.comp (su i)

theorem smooth_slice {u : P → I → C(T,ℂ)} (su : FamilySmooth u) (p : P) (i : I) :
    ContDiff ℝ ∞ (torusLift (u p i)) :=
  (su i).comp (contDiff_const.prodMk contDiff_id)

theorem first_grade_lipschitz {u : P → I → C(T,ℂ)} (su : FamilySmooth u) (p : P)
    {r : ℝ≥0} (B : ∀ i, (2*Real.pi) * torusGrade 1 (u p i) ≤ (r:ℝ)) :
    LipschitzWith r (fun x => displacement u (p,x)) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have H := smooth_slice su p i
  have R := actual_classical_torus_has_all_spectral_grades _ H
  have L : LipschitzWith r (torusLift (u p i)) := by
    apply lipschitzWith_of_nnNorm_fderiv_le (H.differentiable (by simp))
    intro z
    apply NNReal.coe_le_coe.mp
    simpa only [norm_iteratedFDeriv_one,pow_one,coe_nnNorm] using
      ((actual_torus_rapid_classically_smooth _ R).2 1 z).trans
        (by simpa using B i : (2*Real.pi)^1 * torusGrade 1 (u p i) ≤ (r:ℝ))
  have b := lipschitzWith_iff_norm_sub_le.mp L x y
  change ‖(torusLift (u p i) x).re - (torusLift (u p i) y).re‖ ≤ _
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans b

theorem small_displacement {u : P → I → C(T,ℂ)} (su : FamilySmooth u)
    (lo : FirstGradeSmall u) : Small (displacement u) := by
  intro p
  obtain ⟨r,r1,B⟩ := lo p
  exact ⟨r,r1,first_grade_lipschitz su p B⟩

def back (u : P → I → C(T,ℂ)) (p : P) (x : X) : X := (unshift (displacement u) (p,x)).2

theorem back_smooth {u : P → I → C(T,ℂ)} (su : FamilySmooth u)
    (lo : Small (displacement u)) : ContDiff ℝ ∞ (fun z : P × X => back u z.1 z.2) :=
  (unshift_smooth lo (smooth_displacement su)).snd

theorem back_left {u : P → I → C(T,ℂ)} (lo : Small (displacement u)) (p : P) (x : X) :
    back u p (shiftedLift (u p) x) = x :=
  congrArg Prod.snd (unshift_shift lo (p,x))

theorem back_right {u : P → I → C(T,ℂ)} (lo : Small (displacement u)) (p : P) (x : X) :
    shiftedLift (u p) (back u p x) = x := by
  have g : unshift (displacement u) (p,x) = (p,back u p x) :=
    Prod.ext (unshift_first lo _) rfl
  have h := shift_unshift lo (p,x)
  rw [g] at h
  exact congrArg Prod.snd h

theorem back_equivariant {u : P → I → C(T,ℂ)} (lo : Small (displacement u))
    (p : P) (k : Wave I) (x : X) :
    back u p (x + fun i => (k i:ℝ)) = back u p x + fun i => (k i:ℝ) := by
  let a : X := fun i => (k i:ℝ)
  have H : shiftedLift (u p) (back u p x + a) = x+a := by
    have hh : (fun i => (torusLift (u p i) (back u p x+a)).re) =
        fun i => (torusLift (u p i) (back u p x)).re :=
      funext fun i => congrArg Complex.re (actual_lift_periodic (u p i) k _)
    unfold shiftedLift
    rw [hh,add_right_comm]
    exact congrArg (· + a) (back_right lo p x)
  change back u p (x+a) = _
  rw [← H,back_left lo]

def backField (u : P → I → C(T,ℂ)) (p : P) (i : I) (x : X) : ℂ :=
  ((back u p x - x) i : ℝ)

theorem backField_periodic {u : P → I → C(T,ℂ)} (lo : Small (displacement u))
    (p : P) (i : I) : TorusPeriodic (backField u p i) := by
  intro k x
  simp only [backField,back_equivariant lo,add_sub_add_right_eq_sub]

theorem backField_smooth {u : P → I → C(T,ℂ)} (su : FamilySmooth u)
    (lo : Small (displacement u)) (i : I) :
    ContDiff ℝ ∞ (fun z : P × X => backField u z.1 i z.2) :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_pi.mp ((back_smooth su lo).sub contDiff_snd)) i)

def inverseField {u : P → I → C(T,ℂ)} (su : FamilySmooth u)
    (lo : Small (displacement u)) (p : P) (i : I) : C(T,ℂ) :=
  torusDescend (backField u p i) (backField_periodic lo p i)
    (((backField_smooth su lo i).comp (contDiff_const.prodMk contDiff_id)).continuous)

theorem inverseField_lift {u : P → I → C(T,ℂ)} (su : FamilySmooth u)
    (lo : Small (displacement u)) (p : P) (i : I) :
    torusLift (inverseField su lo p i) = backField u p i :=
  actual_torus_descend_lift _ _ _

theorem inverseField_smooth {u : P → I → C(T,ℂ)} (su : FamilySmooth u)
    (lo : Small (displacement u)) : FamilySmooth (inverseField su lo) := by
  intro i
  simp only [inverseField_lift]
  exact backField_smooth su lo i

theorem inverse_shift_lift {u : P → I → C(T,ℂ)} (su : FamilySmooth u)
    (lo : Small (displacement u)) (p : P) :
    shiftedLift (inverseField su lo p) = back u p := by
  funext x i
  simp [shiftedLift,inverseField_lift,backField]

theorem wrap_shift (u : I → C(T,ℂ)) (x : X) :
    actualTorusShift u (torusWrap x) = torusWrap (shiftedLift u x) := rfl

theorem family_inverse_on_torus {u : P → I → C(T,ℂ)} (su : FamilySmooth u)
    (lo : FirstGradeSmall u) :
    ∃ v : P → I → C(T,ℂ), FamilySmooth v ∧
      (∀ p, ∀ i, TorusRapid (v p i)) ∧
      (∀ p, LeftInverse (actualTorusShift (v p)) (actualTorusShift (u p))) ∧
      (∀ p, RightInverse (actualTorusShift (v p)) (actualTorusShift (u p))) ∧
      (∀ p, shiftedLift (v p) = back u p) := by
  have L := small_displacement su lo
  refine ⟨inverseField su L, inverseField_smooth su L, ?_, ?_, ?_, inverse_shift_lift su L⟩
  · exact fun p i => actual_classical_torus_has_all_spectral_grades _
      (smooth_slice (inverseField_smooth su L) p i)
  · intro p z
    rw [← torusWrap_torusRepresentative z,wrap_shift,wrap_shift,inverse_shift_lift,back_left L]
  · intro p z
    rw [← torusWrap_torusRepresentative z,wrap_shift,wrap_shift,inverse_shift_lift,back_right L]

end SAQG.Sections.Gravity.Smooth9
#print axioms SAQG.Sections.Gravity.Smooth9.family_inverse_on_torus
