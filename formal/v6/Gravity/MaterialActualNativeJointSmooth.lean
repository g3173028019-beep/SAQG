import Gravity.MaterialActualNativeJointComputed
import Gravity.MaterialActualNativeCoordinateSmooth

/-! Smoothness on the actual regular tube, not a presumed smooth
solution map: literal dual-frame Jacobian, computed metric decoder,
and exact P/Q axial cofactor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Set Filter
open scoped Topology BigOperators ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark

theorem original_actual_native_mark_covectors_smooth
    (p : ChartParameters) (dy q : MovingInput)
    (hM : ContDiffAt ℝ ∞ (movingActualMark p) (q,dy)) :
    ContDiffAt ℝ ∞ (fun x=>covectorP (movingActualMark p) (x,dy)) q ∧
    ContDiffAt ℝ ∞ (fun x=>covectorS (movingActualMark p) (x,dy)) q := by
  have Q : ContDiffAt ℝ ∞ (fun x : MovingInput=>(x,dy)) q := contDiffAt_id.prodMk contDiffAt_const
  have D := (hM.fderiv_right (by simp : (∞:ℕ∞ω)+1≤∞)).comp q Q
  exact ⟨D.clm_comp contDiffAt_const,D.clm_comp contDiffAt_const⟩

theorem original_actual_native_axial_quantities_smooth
    (p : ChartParameters) (d : Fin 4→MovingInput) (dy : MovingInput)
    (it iz : Fin 4) (V : MovingInput→MovingInput) (m : MovingInput→ℝ) (q : MovingInput)
    (hV : ContDiffAt ℝ ∞ V q) (hm : ContDiffAt ℝ ∞ m q)
    (hM : ContDiffAt ℝ ∞ (movingActualMark p) (q,dy))
    (rank : actualTameNativeAxialDet p (fun x=>(x,dy)) dy (fun _=>d it) (fun _=>d iz) q≠0) :
    let w := fun x=>m x-nativeMaterialMarkResponse p dy V x
    let ξ := actualNativeCoordinateAxial p d dy it iz w
    (∀ i,ContDiffAt ℝ ∞ (fun x=>ξ x i) q) ∧
      ContDiffAt ℝ ∞ (materialAxialVelocity d ξ) q ∧
      ContDiffAt ℝ ∞ (fun x=>V x+materialAxialVelocity d ξ x) q := by
  intro w ξ
  obtain ⟨P,S⟩ := original_actual_native_mark_covectors_smooth p dy q hM
  have R := (S.clm_apply hV).add (P.clm_apply ((hV.fderiv_right (by simp)).clm_apply
    (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : MovingInput=>dy) q)))
  have wr : ContDiffAt ℝ ∞ w q := hm.sub R
  obtain ⟨T,Z⟩ := original_actual_tame_native_axial_smooth p (fun x=>(x,dy)) dy (fun _=>d it) (fun _=>d iz)
    q hM (contDiffAt_id.prodMk contDiffAt_const) contDiffAt_const contDiffAt_const rank
  have H (i : Fin 4) : ContDiffAt ℝ ∞ (fun x=>ξ x i) q := by
    by_cases hi : i=it
    · simpa only [ξ,actualNativeCoordinateAxial,hi,ite_true] using T.mul wr
    · by_cases hj : i=iz
      · have K : iz≠it := fun e=>hi (hj.trans e)
        simpa only [ξ,actualNativeCoordinateAxial,K,hj,ite_false,ite_true] using Z.mul wr
      · simp only [ξ,actualNativeCoordinateAxial,hi,hj,ite_false]
        exact contDiffAt_const
  have V' : ContDiffAt ℝ ∞ (materialAxialVelocity d ξ) q :=
    ContDiffAt.sum (fun i _=> (H i).smul contDiffAt_const)
  exact ⟨H,V',hV.add V'⟩

theorem original_actual_material_axial_tangent_differentiable
    (p : ChartParameters) (d : Fin 4→MovingInput) (ξ : MovingInput→Fin 4→ℝ) (q : MovingInput)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (hξ : ∀ i,ContDiffAt ℝ ∞ (fun x=>ξ x i) q) :
    DifferentiableMaterialTest (actualMaterialTangentField (movingLaboratory p) (movingU p) (movingInv p)
      d ξ) q := by
  have H (i : Fin 4) : ContDiffAt ℝ ∞ (targetVelocity (movingLaboratory p) (movingU p) (movingInv p) (d i)) q :=
    ((analyticAt_pi_iff.mpr (targetVelocity_analytic h.lab h.compact h.inverse (d i)).1).prod
      (targetVelocity_analytic h.lab h.compact h.inverse (d i)).2).contDiffAt.of_le le_top
  have A : ContDiffAt ℝ ∞ (actualMaterialTangentField (movingLaboratory p) (movingU p) (movingInv p) d ξ) q :=
    ContDiffAt.sum (fun i _=>(hξ i).smul (H i))
  exact ⟨fun i=>((contDiffAt_pi.1 A.fst) i).differentiableAt (by simp),
    A.snd.differentiableAt (by simp)⟩

#print axioms original_actual_native_mark_covectors_smooth
#print axioms original_actual_native_axial_quantities_smooth
#print axioms original_actual_material_axial_tangent_differentiable
end SAQG.Sections.Gravity.MaterialGramConnection
