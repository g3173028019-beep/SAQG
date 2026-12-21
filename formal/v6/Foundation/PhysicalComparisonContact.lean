import Foundation.PhysicalComparisonAction
import Foundation.CartanOpenFlux
import Foundation.CutDiagonalGauss

/-! Original §2 real occupied channel and an actual exposed charge in
a neutral oriented pair. It is the actual SU(3) color cap and true
Cartan current, not an independent formal charge variable. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino
noncomputable section

def comparisonColorProjection : Mat3→ₗ[ℂ]Mat3 where
  toFun := contactColorSinglet
  map_add' ψ η := by
    simp [contactColorSinglet,Matrix.trace_add,add_div,add_smul]
  map_smul' c ψ := by
    change contactColorSinglet (c • ψ)=c • contactColorSinglet ψ
    unfold contactColorSinglet
    rw [Matrix.trace_smul,smul_eq_mul,smul_smul,mul_div_assoc]

theorem comparisonColorProjection_idempotent :
    comparisonColorProjection.comp comparisonColorProjection=comparisonColorProjection := by
  apply LinearMap.ext
  exact contactColorSinglet_idempotent

theorem actual_original_shape_color_cap {F : Type} [AddCommGroup F] [Module ℂ F]
    (P : F→ₗ[ℂ]F) (hP : P.comp P=P) :
    (comparisonShapeColorProjector P comparisonColorProjection).comp
      (comparisonShapeColorProjector P comparisonColorProjection)=
        comparisonShapeColorProjector P comparisonColorProjection := by
  unfold comparisonShapeColorProjector
  rw [←TensorProduct.map_comp,hP,comparisonColorProjection_idempotent]

theorem original_neutral_whole_exposed_end (p : StripPoint) :
    ∃ U : SmoothSU3 StripPoint,
      let q := current U p stripTime
      q∈su3SourceSpace ∧ q≠0 ∧ q+(-q)=0 := by
  let U := openCartanField (fun x=>x) (fun _=>(0:ℝ)) contDiff_id contDiff_const
  refine ⟨U,current_mem_su3SourceSpace U p stripTime,?_,by simp⟩
  have E : current U p stripTime=openCartanAxisU := by
    change current (openCartanField (fun x : ℝ=>x) (fun _ : ℝ=>0) contDiff_id contDiff_const) p stripTime=_
    have C := (openCartanField_currents (fun x : ℝ=>x) (fun _ : ℝ=>0) contDiff_id contDiff_const p).1
    rw [C]
    simp
  rw [E]
  intro h
  have norm₂ := openCartanAxes_norm_cross.1
  rw [h] at norm₂
  simp [cutTracePair] at norm₂

#print axioms actual_original_shape_color_cap
#print axioms original_neutral_whole_exposed_end
end
end SAQG.Foundation.WessZumino
