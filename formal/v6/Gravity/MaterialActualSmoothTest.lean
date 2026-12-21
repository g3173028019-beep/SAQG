import Gravity.MaterialFullPullbackVariation

/-! An arbitrary smooth compact test must not be required to be analytic.
Here the background remains the native analytic prepared field, but all
Leibniz formulas hold for a merely differentiable displacement. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
open Set Filter Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.MaterialSecondJets

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def DifferentiableMaterialTest (W : H→Tangent) (q : H) : Prop :=
  (∀ i, DifferentiableAt ℝ (fun x=>(W x).1 i) q) ∧
    DifferentiableAt ℝ (fun x=>(W x).2) q

theorem AnalyticTangent.differentiableMaterialTest {W : H→Tangent} {q : H}
    (hw : AnalyticTangent W q) : DifferentiableMaterialTest W q :=
  ⟨fun i=>(hw.1 i).differentiableAt,hw.2.differentiableAt⟩

private def smoothTraceWeight (κ : ℝ) : M3 →L[ℝ] ℝ :=
  (-κ) • (Complex.reCLM.comp (Matrix.traceLinearMap (Fin 3) ℝ ℂ).toContinuousLinearMap)

theorem actual_target_pair_differentiable (κ : ℝ) {X Y : H→Tangent} {q : H}
    (hX : DifferentiableMaterialTest X q) (hY : DifferentiableMaterialTest Y q) :
    DifferentiableAt ℝ (fun x=>targetPair κ (X x) (Y x)) q := by
  have hc := (smoothTraceWeight κ).differentiableAt.comp q (hX.2.mul hY.2)
  change DifferentiableAt ℝ (fun x=>pair κ (X x).2 (Y x).2) q at hc
  exact ((((((hX.1 0).mul (hY.1 0)).neg.add ((hX.1 1).mul (hY.1 1))).add
    ((hX.1 2).mul (hY.1 2))).add ((hX.1 3).mul (hY.1 3))).add
    ((hX.1 4).mul (hY.1 4))).add hc

private theorem straight_deriv (x u : H) : HasDerivAt (straight x u) u 0 := by
  have h := ((hasDerivAt_id (0:ℝ)).smul_const u).const_add x
  change HasDerivAt (straight x u) (1 • u) 0 at h
  simpa only [one_smul] using h

theorem original_material_smooth_test_pair_partial (κ : ℝ) {U C : H→M3}
    {X Y : H→Tangent} {q : H} (hX : DifferentiableMaterialTest X q)
    (hY : DifferentiableMaterialTest Y q) (u : H) :
    scalarPartial (fun x=>targetPair κ (X x) (Y x)) u q=
      targetPair κ (covariant U C X u q) (Y q)+targetPair κ (X q) (covariant U C Y u q) := by
  have Sq : straight q u 0=q := by simp [straight]
  have D := (actual_target_pair_differentiable κ hX hY).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (straight_deriv q u) (by simp [straight])
  have R (W : H→Tangent) (hW : DifferentiableMaterialTest W q) (i : Fin 5) :
      HasDerivAt (fun s=>(W (straight q u s)).1 i)
        ((covariant U C W u q).1 i) 0 :=
    (hW.1 i).hasFDerivAt.comp_hasDerivAt_of_eq 0 (straight_deriv q u) (by simp [straight])
  have V (W : H→Tangent) (hW : DifferentiableMaterialTest W q) :
      HasDerivAt (fun s=>(W (straight q u s)).2)
        ((covariant U C W u q).2-(1/2:ℝ) • bracket (lieRate U C u q)
          (W (straight q u 0)).2) 0 := by
    have A := hW.2.hasFDerivAt.comp_hasDerivAt_of_eq 0 (straight_deriv q u) (by simp [straight])
    have B : (covariant U C W u q).2-(1/2:ℝ) • bracket (lieRate U C u q)
          (W (straight q u 0)).2 = fderiv ℝ (fun x=>(W x).2) q u := by
      rw [Sq]
      change (fderiv ℝ (fun x=>(W x).2) q u+(1/2:ℝ) • bracket (lieRate U C u q) (W q).2)-
        (1/2:ℝ) • bracket (lieRate U C u q) (W q).2=_
      exact add_sub_cancel_right _ _
    rw [B]
    exact A
  have K := ordinary_laboratory_pair_derivative κ (R X hX) (R Y hY) (V X hX) (V Y hY)
  have K' : HasDerivAt (fun s=>targetPair κ (X (straight q u s)) (Y (straight q u s)))
      (targetPair κ (covariant U C X u q) (Y q)+targetPair κ (X q) (covariant U C Y u q)) 0 := by
    simpa only [Sq] using K
  exact D.unique K'

theorem original_actual_material_smooth_test_response
    (κ : ℝ) {F : H→Laboratory} {U C : H→M3} {q : H}
    (h : AnalyticFieldAt F U C q) {Y : H→Tangent} (hY : DifferentiableMaterialTest Y q)
    (i j : H) :
    materialMetricVariation κ F U C Y i j q =
      scalarPartial (fun x=>targetPair κ (Y x) (targetVelocity F U C j x)) i q+
      scalarPartial (fun x=>targetPair κ (Y x) (targetVelocity F U C i x)) j q-
      2*targetPair κ (Y q) (secondForm F U C i j q) := by
  rw [original_material_smooth_test_pair_partial κ (U:=U) (C:=C) hY
      ((targetVelocity_analytic h.lab h.compact h.inverse j).differentiableMaterialTest) i,
    original_material_smooth_test_pair_partial κ (U:=U) (C:=C) hY
      ((targetVelocity_analytic h.lab h.compact h.inverse i).differentiableMaterialTest) j,
    materialMetricVariation,targetPair_symm κ (targetVelocity F U C i q)]
  change _=_+_-2*targetPair κ (Y q) (covariant U C (targetVelocity F U C j) i q)
  rw [show covariant U C (targetVelocity F U C i) j q =
      covariant U C (targetVelocity F U C j) i q from
      raised_connection_torsion_free h.lab h.compact h.inverse h.inverseOn j i]
  ring

theorem original_material_smooth_test_preserves_support_germ
    (κ : ℝ) {F : H→Laboratory} {U C : H→M3} {q : H}
    (h : AnalyticFieldAt F U C q) {Y : H→Tangent} (hY : DifferentiableMaterialTest Y q)
    (zero : Y =ᶠ[𝓝 q] 0) (i j : H) :
    materialMetricVariation κ F U C Y i j q=0 := by
  have Z (u : H) :
      (fun x=>targetPair κ (Y x) (targetVelocity F U C u x)) =ᶠ[𝓝 q] (fun _=>0) := by
    filter_upwards [zero] with x e
    change Y x=0 at e
    rw [e]
    exact (targetLowering κ (targetVelocity F U C u x)).map_zero
  have A (u v : H) :
      scalarPartial (fun x=>targetPair κ (Y x) (targetVelocity F U C u x)) v q=0 := by
    unfold scalarPartial
    rw [(Z u).fderiv_eq]
    simp
  rw [original_actual_material_smooth_test_response κ h hY,A,A,zero.eq_of_nhds]
  change 0+0-2*targetPair κ 0 (secondForm F U C i j q)=0
  rw [show targetPair κ 0 (secondForm F U C i j q)=0 from
    (targetLowering κ (secondForm F U C i j q)).map_zero]
  ring

#print axioms original_material_smooth_test_pair_partial
#print axioms original_actual_material_smooth_test_response
#print axioms original_material_smooth_test_preserves_support_germ
end SAQG.Sections.Gravity.MaterialGramConnection
