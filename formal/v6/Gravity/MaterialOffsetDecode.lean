import Gravity.MaterialQuietOffsetGram
import Gravity.MaterialSU3Tangent

/-! An actual thirteen-component decoder for the Cartesian × su(3) target.
The lift is a checked inverse of the true offset differential on tangent
vectors, not a parameter count. -/

open Matrix Set Filter
open scoped Matrix Matrix.Norms.Operator ComplexConjugate Topology BigOperators
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference (S)
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1050000
set_option linter.constructorNameAsVariable false

def compactReadings (X : M3) : Fin 8→ℝ :=
  ![(X 0 0).im,(X 1 1).im,(X 0 1).re,(X 0 1).im,
    (X 0 2).re,(X 0 2).im,(X 1 2).re,(X 1 2).im]

def tangentReadings (X : Tangent) (i : Fin 13) : ℝ :=
  Fin.addCases (m:=5) (n:=8) (motive:=fun _ => ℝ) X.1 (compactReadings X.2) i

private theorem lower_from_upper (X : M3) (hX : skewTraceless X) (i j : Fin 3) :
    X i j = -(conj (X j i)) := by
  have h : conj (X j i)=-(X i j) := congrArg (fun M : M3 => M i j) hX.1
  rw [h,neg_neg]

private theorem skew_diagonal_real_zero (X : M3) (hX : skewTraceless X) (i : Fin 3) :
    (X i i).re=0 := by
  have h := congrArg Complex.re (lower_from_upper X hX i i)
  simp only [Complex.neg_re,Complex.conj_re] at h
  linarith

private theorem skew_third_diag (X : M3) (hX : skewTraceless X) :
    X 2 2=-(X 0 0+X 1 1) := by
  have h := hX.2
  simp [Matrix.trace,Matrix.diag,Fin.sum_univ_succ,←add_assoc] at h
  exact eq_neg_of_add_eq_zero_right h

theorem compactReadings_injective_on_su3 (X Y : M3)
    (hX : skewTraceless X) (hY : skewTraceless Y)
    (h : compactReadings X=compactReadings Y) : X=Y := by
  have h0 : (X 0 0).im=(Y 0 0).im := congrFun h 0
  have h1 : (X 1 1).im=(Y 1 1).im := congrFun h 1
  have h00 : X 0 0=Y 0 0 := Complex.ext
    ((skew_diagonal_real_zero X hX 0).trans (skew_diagonal_real_zero Y hY 0).symm) h0
  have h11 : X 1 1=Y 1 1 := Complex.ext
    ((skew_diagonal_real_zero X hX 1).trans (skew_diagonal_real_zero Y hY 1).symm) h1
  have h01 : X 0 1=Y 0 1 := Complex.ext (congrFun h 2) (congrFun h 3)
  have h02 : X 0 2=Y 0 2 := Complex.ext (congrFun h 4) (congrFun h 5)
  have h12 : X 1 2=Y 1 2 := Complex.ext (congrFun h 6) (congrFun h 7)
  have h10 : X 1 0=Y 1 0 := by rw [lower_from_upper X hX,lower_from_upper Y hY,h01]
  have h20 : X 2 0=Y 2 0 := by rw [lower_from_upper X hX,lower_from_upper Y hY,h02]
  have h21 : X 2 1=Y 2 1 := by rw [lower_from_upper X hX,lower_from_upper Y hY,h12]
  have h22 : X 2 2=Y 2 2 := by rw [skew_third_diag X hX,skew_third_diag Y hY,h00,h11]
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

theorem tangentReadings_injective_on_su3 (X Y : Tangent)
    (hX : skewTraceless X.2) (hY : skewTraceless Y.2)
    (h : tangentReadings X=tangentReadings Y) : X=Y := by
  apply Prod.ext
  · funext i
    have hi := congrFun h (Fin.castAdd 8 i)
    simpa only [tangentReadings,Fin.addCases_left] using hi
  · apply compactReadings_injective_on_su3 _ _ hX hY
    funext i
    have hi := congrFun h (Fin.natAdd 5 i)
    simpa only [tangentReadings,Fin.addCases_right] using hi

def tangentReadingLinear : Tangent→ₗ[ℝ]FieldOffsets where
  toFun := tangentReadings
  map_add' X Y := by
    funext k
    induction k using Fin.addCases (m:=5) (n:=8) with
    | left i => simp [tangentReadings]
    | right i =>
      simp only [tangentReadings,Fin.addCases_right,Pi.add_apply,Prod.snd_add]
      fin_cases i <;> simp [compactReadings,Complex.add_re,Complex.add_im]
  map_smul' a X := by
    funext k
    induction k using Fin.addCases (m:=5) (n:=8) with
    | left i => simp [tangentReadings]
    | right i =>
      simp only [tangentReadings,Fin.addCases_right,Pi.smul_apply,Prod.snd_smul]
      fin_cases i <;> simp [compactReadings,real_smul_matrix,Complex.mul_re,Complex.mul_im]

def offsetTangentLinear (p : ChartParameters) (q : MovingInput) : FieldOffsets→ₗ[ℝ] Tangent where
  toFun v := targetVelocity (movingLaboratory p) (movingU p) (movingInv p) (offsetDirection v) q
  map_add' v w := by
    have he : offsetDirection (v+w)=offsetDirection v+offsetDirection w := by
      simp [offsetDirection]
    rw [he,targetVelocity_add]
  map_smul' a v := by
    change targetVelocity _ _ _ (offsetDirection (a • v)) q =
      a • targetVelocity _ _ _ (offsetDirection v) q
    have he : offsetDirection (a • v)=a • offsetDirection v := by simp [offsetDirection]
    rw [he]
    apply Prod.ext
    · funext i
      exact map_smul (fderiv ℝ (fun r => movingLaboratory p r i) q) a (offsetDirection v)
    · change movingInv p q*(fderiv ℝ (movingU p) q (a • offsetDirection v))=
        a • (movingInv p q*(fderiv ℝ (movingU p) q (offsetDirection v)))
      rw [map_smul,Matrix.mul_smul]

def offsetDecodedMatrix (p : ChartParameters) (q : MovingInput) : Matrix (Fin 13) (Fin 13) ℝ :=
  (tangentReadingLinear.comp (offsetTangentLinear p q)).toMatrix'

theorem offsetDecodedMatrix_eval (p : ChartParameters) (q : MovingInput) (v : FieldOffsets) :
    offsetDecodedMatrix p q *ᵥ v=tangentReadings (offsetTangentLinear p q v) := by
  unfold offsetDecodedMatrix
  rw [LinearMap.toMatrix'_mulVec]
  rfl

theorem quiet_actual_offset_injective (p : ChartParameters) (q : Spacetime)
    (hκ : 0<p.κ) (hk : p.k≠0) (hθ : 0<p.θ) (hθπ : p.θ<Real.pi)
    (hRad : 0<S p.S0 (cx (q,0))^2-p.d^2)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (q,0)) :
    Function.Injective (offsetTangentLinear p (q,0)) := by
  intro v w he
  funext i
  have hd := exact_quiet_offset_Gram_det_nonzero p q hκ hk hθ hθπ hRad h
  rw [exact_quiet_offset_Gram_diagonal p q hκ h,Matrix.det_diagonal] at hd
  have hw : quietOffsetWeights p q i≠0 := Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ i)
  have hg := congrArg (fun a : Tangent =>
    targetPair p.κ a (quietTargetDirection p q (Pi.single i 1))) he
  change targetPair p.κ (quietTargetDirection p q v) (quietTargetDirection p q (Pi.single i 1))=
    targetPair p.κ (quietTargetDirection p q w) (quietTargetDirection p q (Pi.single i 1)) at hg
  rw [actual_quiet_offset_pair p q _ _ hκ h,actual_quiet_offset_pair p q _ _ hκ h] at hg
  have hsingle (u : FieldOffsets) :
      (∑ k : Fin 13, quietOffsetWeights p q k*u k*((Pi.single i (1:ℝ) : FieldOffsets) k))=
        quietOffsetWeights p q i*u i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k hk hki
      simp [Pi.single_apply,hki]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hsingle v,hsingle w] at hg
  exact mul_left_cancel₀ hw hg

theorem quiet_actual_decoder_nondegenerate (p : ChartParameters) (q : Spacetime)
    (hκ : 0<p.κ) (hk : p.k≠0) (hθ : 0<p.θ) (hθπ : p.θ<Real.pi)
    (hRad : 0<S p.S0 (cx (q,0))^2-p.d^2)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (q,0)) :
    (offsetDecodedMatrix p (q,0)).det≠0 := by
  have hh : Function.Injective (offsetDecodedMatrix p (q,0)).mulVec := by
    intro a b hEq
    change offsetDecodedMatrix p (q,0) *ᵥ a=offsetDecodedMatrix p (q,0) *ᵥ b at hEq
    rw [offsetDecodedMatrix_eval,offsetDecodedMatrix_eval] at hEq
    apply quiet_actual_offset_injective p q hκ hk hθ hθπ hRad h
    exact tangentReadings_injective_on_su3 _ _
      (actual_moving_body_tangent p (q,0) (offsetDirection a) h.compact)
      (actual_moving_body_tangent p (q,0) (offsetDirection b) h.compact) hEq
  exact ((offsetDecodedMatrix p (q,0)).isUnit_iff_isUnit_det.mp
    (Matrix.mulVec_injective_iff_isUnit.mp hh)).ne_zero

def decodedOffsetLift (p : ChartParameters) (q : MovingInput) (Y : Tangent) : FieldOffsets :=
  (offsetDecodedMatrix p q)⁻¹ *ᵥ tangentReadings Y

theorem decoded_offset_lift_surjective (p : ChartParameters) (q : MovingInput) (Y : Tangent)
    (hU : AnalyticAt ℝ (movingU p) q) (hY : skewTraceless Y.2)
    (hD : (offsetDecodedMatrix p q).det≠0) :
    offsetTangentLinear p q (decodedOffsetLift p q Y)=Y := by
  let v : FieldOffsets := decodedOffsetLift p q Y
  change offsetTangentLinear p q v=Y
  have hv : skewTraceless (offsetTangentLinear p q v).2 := by
    exact actual_moving_body_tangent p q (offsetDirection v) hU
  apply tangentReadings_injective_on_su3 _ _ hv hY
  rw [←offsetDecodedMatrix_eval]
  change offsetDecodedMatrix p q *ᵥ ((offsetDecodedMatrix p q)⁻¹ *ᵥ tangentReadings Y)=tangentReadings Y
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD),Matrix.one_mulVec]

def decodedConnectionCorrection (p : ChartParameters) (q v : MovingInput) : MovingInput :=
  offsetDirection (decodedOffsetLift p q
    (secondForm (movingLaboratory p) (movingU p) (movingInv p) v v q))

/-- The correction GΓ from the previous mark/Gram bridge is now actually
constructed where the analytic offset decoder determinant remains nonzero. -/
theorem decoded_connection_correction_exact (p : ChartParameters) (q v : MovingInput)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (hD : (offsetDecodedMatrix p q).det≠0) :
    targetVelocity (movingLaboratory p) (movingU p) (movingInv p)
      (decodedConnectionCorrection p q v) q =
      secondForm (movingLaboratory p) (movingU p) (movingInv p) v v q :=
  decoded_offset_lift_surjective p q _ h.compact (actual_moving_body_second_tangent p q v v h) hD

#print axioms compactReadings_injective_on_su3
#print axioms quiet_actual_decoder_nondegenerate
#print axioms decoded_offset_lift_surjective
#print axioms decoded_connection_correction_exact

end
end SAQG.Sections.Gravity.MaterialGramConnection

