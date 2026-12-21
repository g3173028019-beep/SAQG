import Smooth9Registered

/-! §9. The field being estimated is the field used in the registered
differential. The angular mark is assumed smooth, not analytic.
The coefficient assembly follows MaterialActualTameJointEstimate, with
the mark hypothesis weakened back to that of the registered theorem. -/
noncomputable section
open Function Filter UnitAddTorus Finset Set Matrix
open scoped BigOperators Topology ContDiff NNReal Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Smooth9
open SAQG.Sections.Gravity.MaterialNash SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open MaterialLinearExpression
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option linter.unusedSectionVars false
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark
local notation "D" => originalMaterialSpacetimeDirections
local notation "E" => originalMaterialSpacetimeDual
local notation "I" => Fin 4

def registeredW (p : ChartParameters) (N : MovingInput→Fin 9→Tangent)
    (H : MovingInput→MaterialSmallMatrix) (m : MovingInput→ℝ) (x : MovingInput) :=
  let V := nativeComputedMetricOffset p D N H
  let w := fun y => m y - nativeMaterialMarkResponse p (D 3) V y
  V x + materialAxialVelocity D (actualNativeCoordinateAxial p D (D 3) 0 2 w) x

private theorem mark_eq (p : ChartParameters) (dy : MovingInput) (v : MovingInput → FieldOffsets)
    (q : MovingInput) (vD : DifferentiableAt ℝ (fun y=>offsetDirection (v y)) q) :
    nativeMaterialMarkResponse p dy (fun y=>offsetDirection (v y)) q =
      actualNativeDirectionalMarkVariation p (fun x => (x,dy)) v dy q := by
  let V := fun y=>offsetDirection (v y)
  have dv : DifferentiableAt ℝ v q := vD.snd
  let L := ContinuousLinearMap.inr ℝ Spacetime FieldOffsets
  have e : fderiv ℝ V q dy =
      offsetDirection (fun i => scalarPartial (fun x => v x i) dy q) := by
    have F : fderiv ℝ V q = L.comp (fderiv ℝ v q) := (L.hasFDerivAt.comp q dv.hasFDerivAt).fderiv
    have G : (fun i => scalarPartial (fun x => v x i) dy q) = fderiv ℝ v q dy := by
      funext i
      let K : FieldOffsets →L[ℝ] ℝ := ContinuousLinearMap.proj i
      exact congrArg (fun A : MovingInput →L[ℝ] ℝ => A dy)
        ((K.hasFDerivAt.comp q dv.hasFDerivAt).fderiv)
    rw [F,G]
    rfl
  have R : nativeMaterialMarkResponse p dy V q =
      actualNativeDirectionalMarkVariation p (fun x => (x,dy)) v dy q := by
    unfold nativeMaterialMarkResponse
    rw [e]
    rfl
  exact R

theorem registeredW_eq (p : ChartParameters) (N : MovingInput→Fin 9→Tangent)
    (H : MovingInput→MaterialSmallMatrix) (m : MovingInput→ℝ) (q : MovingInput)
    (vD : DifferentiableAt ℝ (nativeComputedMetricOffset p D N H) q) :
    registeredW p N H m q = actualTameNativeJointLift p D N (nativeComputedMissing p D N)
      H m (fun x => (x,D 3)) (D 3) (fun _ => D 0) (fun _ => D 2) q := by
  let v := actualDecodedMaterialMetricTest p D N (nativeComputedMissing p D N) H
  let V := nativeComputedMetricOffset p D N H
  have R := mark_eq p (D 3) v q vD
  unfold registeredW actualTameNativeJointLift
  dsimp only
  rw [original_actual_native_axial_matches_coordinate_vector p D (D 3) 0 2 (by decide)]
  unfold nativeComputedMetricOffset actualTameNativeAxialCorrection
  dsimp only
  unfold v at R
  rw [R]

theorem smooth_readout_coefficients (p : ChartParameters) (N : MovingInput→Fin 9→Tangent)
    (C : MovingInput → MaterialSmallMatrix) (O : Set MovingInput)
    (hD : ∀ i, SmoothCoefficients O (actualTameDecodedMetricExpression p D N C i))
    (hm : ∀ q∈O,ContDiffAt ℝ ∞ (movingActualMark p) (q,D 3)) :
    SmoothCoefficients O (actualTameMarkReadoutExpression p D N C (fun x => (x,D 3)) (D 3)) := by
  have read (q : MovingInput) (hq : q∈O) (w : MovingInput × MovingInput) :
      ContDiffAt ℝ ∞ (fun x => fderiv ℝ (movingActualMark p) (x,D 3) w) q :=
    (((hm q hq).fderiv_right (by simp : (∞:ℕ∞ω)+1≤∞)).comp q
      (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const
  refine ⟨smoothCoefficients_finSum _ _ _ (fun i=>⟨?_,hD i⟩),
    smoothCoefficients_finSum _ _ _ (fun i=>⟨?_,hD i⟩)⟩
  · exact fun q hq => (read q hq (actualTameMarkBasis i,0)).contDiffWithinAt
  · exact fun q hq => (read q hq (0,actualTameMarkBasis i)).contDiffWithinAt

theorem registeredW_Ck (p : ChartParameters) (N : MovingInput→Fin 9→Tangent)
    (ell : MovingInput→L[ℝ]ℝ) (η : MovingInput→ℝ) {O K : Set MovingInput}
    (hO : IsOpen O) (hK : IsCompact K) (sub : K⊆O)
    (data : ∀ q∈O,OriginalNativeAxialCollarData p D N q)
    (hm : ∀ q∈O,ContDiffAt ℝ ∞ (movingActualMark p) (q,D 3))
    (rank : ∀ q∈O,actualTameNativeAxialDet p (fun x => (x,D 3)) (D 3)
      (fun _ => D 0) (fun _ => D 2) q ≠ 0)
    (hη : ContDiffOn ℝ ∞ η O) (k : ℕ) :
    ∃ L≥0,∀ (H : MovingInput→MaterialSmallMatrix) (m : MovingInput→ℝ),
      (∀ q∈O,MaterialSmoothRows H q) → ContDiffOn ℝ ∞ m O →
      ∀ B≥0,(∀ x∈K,∀ i n,n≤k+3 → ‖iteratedFDeriv ℝ n (actualJointMetricMarkSlots H m i) x‖≤B) →
      ∀ x∈K,∀ j≤k, ‖iteratedFDeriv ℝ j (fun y => η y * ell (registeredW p N H m y)) x‖ ≤ L*B := by
  let C := nativeComputedMissing p D N
  let z := fun x : MovingInput => (x,D 3)
  let V := actualTameNativeJointExpression p D N C z (D 3) (fun _=>D 0) (fun _=>D 2) ell
  have F (q : MovingInput) (hq : q∈O) := (data q hq).physical
  have G (q : MovingInput) (hq : q∈O) := (data q hq).gramRegular.self_of_nhds
  have ec (j : Fin 13) := original_computed_metric_expression_coefficients p.κ
    (movingLaboratory p) (movingU p) (movingInv p) D N (actualTameNativeReading j) O
    F (fun q hq => (data q hq).normals) G (fun q hq => (data q hq).normalRank.self_of_nhds)
    (fun q hq => (data q hq).CRegular.self_of_nhds) (fun q hq => (data q hq).curlRegular)
  have eD (j : Fin 13) : SmoothCoefficients O (actualTameDecodedMetricExpression p D N C j) :=
    original_actual_tame_decoded_metric_coefficients p D N C j O F
      (fun q hq => (data q hq).decoderRegular.self_of_nhds) (fun i =>
      actualMetricExpression_coefficients_smooth p.κ (movingLaboratory p)
        (movingU p) (movingInv p) D N C (actualTameNativeReading i) O (ec i))
  have eM := smooth_readout_coefficients p N C O eD hm
  have eS : SmoothCoefficients O V := original_actual_tame_native_joint_coefficients
    p D N C z (D 3) (fun _=>D 0) (fun _=>D 2) ell O eD eM
    (fun _ _ => contDiffAt_id.prodMk contDiffAt_const) hm (fun _ _=>contDiffAt_const)
    (fun _ _=>contDiffAt_const) rank
  have er : order V ≤ 3 := original_actual_tame_native_joint_expression_order p D N C z
    (D 3) (fun _=>D 0) (fun _=>D 2) ell
  obtain ⟨L,L0,Q⟩ := cutoff_finite_compact_Ck_bound V η hO hK sub eS hη k
  refine ⟨L,L0,?_⟩
  intro H m sh sm B B0 bounds x hx j hj
  have vD := original_actual_computed_native_offset_regular_on p D N H hO data sh
  have heq : EqOn (fun y=>η y*eval (actualJointMetricMarkSlots H m) V y)
      (fun y=>η y*ell (registeredW p N H m y)) O := by
    intro y hy
    dsimp only
    rw [registeredW_eq _ _ _ _ y ((vD y hy).differentiableAt (by simp))]
    exact congrArg (fun a : ℝ=>η y*a) (original_actual_tame_native_joint_expression_exact
      p D N C H m z (D 3) (fun _=>D 0) (fun _=>D 2) ell hO G hy)
  have hb : ∀ q∈K,∀ i n,n≤k+order V → ‖iteratedFDeriv ℝ n (actualJointMetricMarkSlots H m i) q‖≤B :=
    fun q hq i n hn=>bounds q hq i n (hn.trans (Nat.add_le_add_left er k))
  have nh (i : Option (Fin 4×Fin 4)) : ContDiffOn ℝ ∞ (actualJointMetricMarkSlots H m i) O :=
    Option.casesOn i sm (fun ij y hy=>(sh y hy ij.1 ij.2).contDiffWithinAt)
  have ex := sub hx
  have FDerivEq : iteratedFDeriv ℝ j (fun y=>η y*eval (actualJointMetricMarkSlots H m) V y) x =
      iteratedFDeriv ℝ j (fun y=>η y*ell (registeredW p N H m y)) x := (iteratedFDerivWithin_of_isOpen j hO ex).symm.trans
      ((iteratedFDerivWithin_congr heq ex j).trans (iteratedFDerivWithin_of_isOpen j hO ex))
  rw [←FDerivEq]
  exact Q (actualJointMetricMarkSlots H m) nh B B0 hb x hx j hj

end SAQG.Sections.Gravity.Smooth9
#print axioms SAQG.Sections.Gravity.Smooth9.registeredW_eq
#print axioms SAQG.Sections.Gravity.Smooth9.registeredW_Ck
