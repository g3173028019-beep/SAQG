import CK.QuietFrozenReference
import Gravity.MaterialCKTemporalJoint
/-! The manuscript's two quadratic temporal controls change just
P and the final completed physical reading. Q retains the actual
minus angular derivative and lower remainder: the angular derivative
of the constant control is zero. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialGramProjection
open Filter Set Matrix
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1300000

def actualTemporalControlRows (τ : ℝ×ℝ) : FieldOffsets :=
  Fin.addCases (m:=10) (n:=3) (fun _=>0) ![τ.1,0,τ.2]

def actualTemporalAddControls (g : CKForcing) (b : ℝ) (τ : ℝ×ℝ) : CKForcing :=
  {g with registerP:=g.registerP+b*τ.1,completion:=g.completion+b*τ.2}

def actualTemporalControlOffsets (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (τ : ℝ×ℝ) : FieldOffsets :=
  (analyticCKMatrix p j N)⁻¹ *ᵥ actualTemporalControlRows τ

def actualTemporalControlRate (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (τ : ℝ×ℝ) : MovingInput :=
  offsetDirection (actualTemporalControlOffsets p j N τ)

theorem actual_temporal_control_prescribes_literal_two_rows (p : ChartParameters) (j : LowerCKJet)
    (g : CKForcing) (b : ℝ) (τ : ℝ×ℝ) :
    analyticCKRHS p j (actualTemporalAddControls g b τ)=analyticCKRHS p j g+b • actualTemporalControlRows τ := by
  funext i
  induction i using Fin.addCases (m:=10) (n:=3) with
  | left k =>
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,analyticCKRHS,actualTemporalControlRows,Fin.addCases_left,mul_zero,add_zero]
    rfl
  | right k =>
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,analyticCKRHS,actualTemporalControlRows,Fin.addCases_right,actualTemporalAddControls]
    fin_cases k
    · rfl
    · change _ = _+b*0
      rw [mul_zero,add_zero];rfl
    · rfl

private theorem ordinary_offset_affine_add (a w : FieldOffsets) (b : ℝ) (c : MovingInput) :
    offsetDirection (a+b • w)-c=offsetDirection a-c+b • offsetDirection w := by
  apply Prod.ext
  · change (0:Spacetime)-c.1=(0:Spacetime)-c.1+b • (0:Spacetime)
    rw [smul_zero,add_zero]
  · change a+b • w-c.2=a-c.2+b • w
    abel

theorem actual_temporal_ordinary_solver_has_exact_control_increment (p : ChartParameters)
    (j : LowerCKJet) (g : CKForcing) (N : Tangent) (b : ℝ) (τ : ℝ×ℝ) :
    solvedOrdinaryCK p j (actualTemporalAddControls g b τ) N=
      solvedOrdinaryCK p j g N+b • actualTemporalControlRate p j N τ := by
  unfold solvedOrdinaryCK solvedCovariantCK actualTemporalControlRate actualTemporalControlOffsets
  rw [actual_temporal_control_prescribes_literal_two_rows,Matrix.mulVec_add,Matrix.mulVec_smul]
  exact ordinary_offset_affine_add _ _ _ _

theorem actual_temporal_control_coefficients_are_analytic
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {x : D}
    (p : ChartParameters) {j : D→LowerCKJet} {N : D→Tangent} (τ : ℝ×ℝ)
    (hj : AnalyticCKJetAt j x) (hN : AnalyticTangent N x)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (j x).point)
    (hM : AnalyticAt ℝ (movingActualMark p) ((j x).point,(j x).spatialRate 2))
    (rank : (analyticCKMatrix p (j x) (N x)).det≠0) :
    AnalyticAt ℝ (fun q=>actualTemporalControlRate p (j q) (N q) τ) x := by
  have R:=(original_CK_actual_common_rows_joint_analytic p hj hN hF hM).nonsing_inv rank
  have A : AnalyticAt ℝ (fun q=>actualTemporalControlOffsets p (j q) (N q) τ) x := by
    apply AnalyticAt.pi;intro i
    unfold actualTemporalControlOffsets Matrix.mulVec dotProduct
    exact Finset.analyticAt_fun_sum Finset.univ fun k _=>(R i k).mul analyticAt_const
  exact (analyticAt_const : AnalyticAt ℝ (fun _ : D=>(0:Spacetime)) x).prod A

theorem actual_temporal_control_rate_exact_readings (p : ChartParameters)
    (j : LowerCKJet) (N : Tangent) (τ : ℝ×ℝ) (h : (analyticCKMatrix p j N).det≠0) :
    analyticCKMatrix p j N *ᵥ (actualTemporalControlRate p j N τ).2=actualTemporalControlRows τ := by
  change analyticCKMatrix p j N *ᵥ ((analyticCKMatrix p j N)⁻¹ *ᵥ actualTemporalControlRows τ)=_
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mulVec]

#print axioms actual_temporal_control_prescribes_literal_two_rows
#print axioms actual_temporal_ordinary_solver_has_exact_control_increment
#print axioms actual_temporal_control_coefficients_are_analytic
#print axioms actual_temporal_control_rate_exact_readings
end
end SAQG.Sections.Gravity.MaterialGramConnection
