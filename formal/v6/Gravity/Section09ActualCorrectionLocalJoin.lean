import Gravity.Section09ActualCorrectionMovingMark
import Gravity.Section09ActualCorrectionProjectedNormals
import Smooth9Estimate

/-! Exact same-operator specialization of the local handoff. The
handoff's one-high-factor bound is about the original displacement,
but holds at fixed native coefficients; its identity specialization
does not assert the open-ball current-history estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Matrix Filter
open scoped Topology BigOperators ContDiff Matrix Matrix.Norms.Operator NNReal
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The reference normal frame is a fixed profile on the native chart.
Projection changes it with the current induced Gram, not a separate
history variable. -/
def nativeCorrectionProjectedProfile (p : ChartParameters) (X : H→MovingInput)
    (d : Fin 4→H) (N : H→Fin 9→Tangent) (q : H) (j : Fin 9) : Tangent :=
  nativeCorrectionNormalProjection p.κ (fun i=>targetVelocity (movingLaboratory p∘X)
    (movingU p∘X) (movingInv p∘X) (d i) q) (N q j)

def actualMovingRegisteredOffset (p : ChartParameters) (X : H→MovingInput)
    (d : Fin 4→H) (N : H→Fin 9→Tangent) (h : H→MaterialSmallMatrix) (q : H) : MovingInput :=
  let F := movingLaboratory p∘X
  let U := movingU p∘X
  let Ui := movingInv p∘X
  let C := fun x=>actualMaterialMissingArray p.κ F U Ui x d (N x)
  offsetDirection (decodedOffsetLift p (X q) (actualMaterialLocalMetricTest p.κ F U Ui d N C h q))

def actualMovingRegisteredW (p : ChartParameters) (X : H→MovingInput)
    (d : Fin 4→H) (N : H→Fin 9→Tangent)
    (h : H→MaterialSmallMatrix) (m : H→ℝ) (q : H) : MovingInput :=
  let V := actualMovingRegisteredOffset p X d N h
  let w := fun x=>m x-actualMovingMarkResponse p X V (d 3) x
  V q + actualMovingMarkAxialDisplacement p X d w q

theorem local_smooth9_offset_is_identity_specialization
    (p : ChartParameters) (d : Fin 4→MovingInput) (N : MovingInput→Fin 9→Tangent)
    (h : MovingInput→MaterialSmallMatrix) :
    actualMovingRegisteredOffset p id d N h=nativeComputedMetricOffset p d N h := by
  rfl

theorem local_smooth9_mark_is_identity_specialization
    (p : ChartParameters) (V : MovingInput→MovingInput) (dy : MovingInput) :
    actualMovingMarkResponse p id V dy=nativeMaterialMarkResponse p dy V := by
  funext q
  simp only [actualMovingMarkResponse,actualMovingMarkS,actualMovingMarkP,actualMovingMarkJet,
    nativeMaterialMarkResponse,fderiv_id,ContinuousLinearMap.id_apply,id_eq]

theorem local_smooth9_axial_is_identity_specialization
    (p : ChartParameters) (d : Fin 4→MovingInput)
    (w : MovingInput→ℝ) (q : MovingInput) :
    actualMovingMarkAxialDisplacement p id d w q =
      materialAxialVelocity d (actualNativeCoordinateAxial p d (d 3) 0 2 w) q := by
  rw [original_actual_native_axial_matches_coordinate_vector p d (d 3) 0 2 (by decide)]
  have P : actualMovingMarkP p id (d 3) =
      fun x=>covectorP (movingActualMark p) (x,d 3) := by
    funext x
    simp only [actualMovingMarkP,actualMovingMarkJet,fderiv_id,ContinuousLinearMap.id_apply,id_eq]
  have Q : actualMovingMarkQ p id (d 3) q =
      actualTameNativeAngularQ p (fun x=>(x,d 3)) (d 3) q := by
    simp only [actualMovingMarkQ,actualMovingMarkS,actualMovingMarkJet,actualTameNativeAngularQ,
      fderiv_id,ContinuousLinearMap.id_apply,id_eq,P]
  unfold actualMovingMarkAxialDisplacement actualMovingMarkAxialFactor actualMovingMarkAxialDet
    actualTameNativeAxialCorrection actualTameNativeAxialT actualTameNativeAxialZ actualTameNativeAxialDet
  simp only [show (2:Fin 4)≠0 by decide,ite_true,ite_false,
    fderiv_id,ContinuousLinearMap.id_apply,P,Q]

theorem local_smooth9_displacement_is_identity_specialization
    (p : ChartParameters) (N : MovingInput→Fin 9→Tangent)
    (h : MovingInput→MaterialSmallMatrix) (m : MovingInput→ℝ) :
    actualMovingRegisteredW p id originalMaterialSpacetimeDirections N h m =
      SAQG.Sections.Gravity.Smooth9.registeredW p N h m := by
  funext q
  unfold actualMovingRegisteredW SAQG.Sections.Gravity.Smooth9.registeredW
  simp only [local_smooth9_offset_is_identity_specialization,local_smooth9_mark_is_identity_specialization,
    local_smooth9_axial_is_identity_specialization]

theorem local_registered_normal_profile_exact_at_identity
    (p : ChartParameters) (d : Fin 4→MovingInput) (N : MovingInput→Fin 9→Tangent)
    {O : Set MovingInput}
    (normal : ∀ q∈O,∀ j i,targetPair p.κ (N q j)
      (targetVelocity (movingLaboratory p) (movingU p) (movingInv p) (d i) q)=0) :
    EqOn (nativeCorrectionProjectedProfile p id d N) N O := by
  intro q hq
  funext j
  simp only [nativeCorrectionProjectedProfile,Function.comp_id]
  exact original_native_correction_projection_fixes_registered_normal p.κ _ (N q j) (normal q hq j)

section DonorEstimate
open SAQG.Sections.Gravity.MaterialNash SAQG.Sections.Gravity.Smooth9
open UnitAddTorus
local notation "I" => Fin 4
local notation "T" => Torus I
local notation "B" => Plane I
local notation "D" => originalMaterialSpacetimeDirections
local notation "E" => originalMaterialSpacetimeDual

/-- Local donor's inverse-pullback estimate, on exactly the moving
operator's reference specialization, hence with the same rank, angular
normalization, external mask and order k+3. No moving-X estimate is
deduced from a frozen coefficient constant. -/
theorem local_smooth9_one_high_grade_for_same_reference_correction
    (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (p : ChartParameters) (N : MovingInput→Fin 9→Tangent)
    (ell : MovingInput→L[ℝ]ℝ) (η : MovingInput→ℝ) {O K : Set MovingInput}
    (hO : IsOpen O) (hK : IsCompact K) (sub : K⊆O)
    (data : ∀ q∈O,OriginalNativeAxialCollarData p D N q)
    (hm : ∀ q∈O,ContDiffAt ℝ ∞ (movingActualMark p) (q,D 3))
    (rank : ∀ q∈O,actualTameNativeAxialDet p (fun x => (x,D 3)) (D 3)
      (fun _ => D 0) (fun _ => D 2) q ≠ 0)
    (hη : ContDiffOn ℝ ∞ η O) (k : ℕ) (r : ℝ≥0) (hr : r < 1) :
    ∃ L≥0, ∃ coeff : ℕ → ℝ, (∀ n, 1 ≤ coeff n) ∧
      ∀ (u : P → I → C(T,ℂ)), FamilySmooth (d:=3) u → FirstGradeSmall (d:=3) u →
      ∀ a, (∀ i, 2*Real.pi*torusGrade 1 (u a i) ≤ (r:ℝ)) →
      ∀ (h : I → I → C(T,ℂ)), (∀ i j, TorusRapid (h i j)) →
      ∀ (c : Spacetime ≃L[ℝ] B) (m : MovingInput → ℝ), ContDiffOn ℝ ∞ m O →
      ∀ M≥0, (∀ x∈K, ∀ n≤k+3, ‖iteratedFDeriv ℝ n m x‖ ≤ M) →
      let H := actualMaterialTensorPullback (nativeMap c (back (d:=3) u a)) D E
        (tensorLift h ∘ cover c)
      ∀ x∈K, ∀ j≤k,
      ‖iteratedFDeriv ℝ j (fun y=>η y * ell (actualMovingRegisteredW p id D N H m y)) x‖ ≤
        L * (M + costAll c (u a) h coeff k) := by
  simpa only [local_smooth9_displacement_is_identity_specialization] using
    (native_displacement_one_high_grade P p N ell η hO hK sub data hm rank hη k r hr)

end DonorEstimate

#print axioms local_smooth9_offset_is_identity_specialization
#print axioms local_smooth9_mark_is_identity_specialization
#print axioms local_smooth9_axial_is_identity_specialization
#print axioms local_smooth9_displacement_is_identity_specialization
#print axioms local_registered_normal_profile_exact_at_identity
#print axioms local_smooth9_one_high_grade_for_same_reference_correction
end SAQG.Sections.Gravity.MaterialGramConnection
