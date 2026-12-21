import Gravity.MaterialActualNativeJointCurve
import Gravity.MaterialActualAxialPullbackComp
import Gravity.MaterialActualMetricAxialCompensation

/-! Actual cancellation for one native joint material curve in a
non-identity axial coordinate collar, with genuine inverse pullback.
The ten-equation right inverse and native mark test are separate inputs
from the already-computed local lift, not assumed pullback identities. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder

private theorem original_native_curve_lie_identity
    (p : ChartParameters) (d : Fin 4→MovingInput) (W : MovingInput→MovingInput)
    (ξ : MovingInput→Fin 4→ℝ) (u : MovingInput)
    (hW : ∀ᶠ x in 𝓝 u,ContDiffAt ℝ ∞ W x ∧
      MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) x) (a b : Fin 4) :
    materialNativeLie (fun x=>nativeMaterialVariationMetric p d W (0,x)) d ξ u a b =
      actualMaterialLieMetric p.κ (movingLaboratory p) (movingU p) (movingInv p) d ξ a b u := by
  have E (i j : Fin 4) :
      (fun x=>nativeMaterialVariationMetric p d W (0,x) i j)=ᶠ[𝓝 u]
        inducedGram p.κ (movingLaboratory p) (movingU p) (movingInv p) (d i) (d j) :=
    hW.mono (fun x hx=>original_actual_native_variation_metric_at_zero p d hx.1 hx.2 i j)
  have S (i j : Fin 4) :
      inducedGram p.κ (movingLaboratory p) (movingU p) (movingInv p) (d i) (d j) u =
      inducedGram p.κ (movingLaboratory p) (movingU p) (movingInv p) (d j) (d i) u :=
    targetPair_symm p.κ _ _
  simp only [materialNativeLie,actualMaterialLieMetric,scalarPartial,(E a b).fderiv_eq,
    fun i j=>(E i j).eq_of_nhds,Finset.sum_add_distrib]
  rw [show (∑ k,fderiv ℝ (fun x=>ξ x k) u (d b) *
    inducedGram p.κ (movingLaboratory p) (movingU p) (movingInv p) (d a) (d k) u)=
      ∑ k,fderiv ℝ (fun x=>ξ x k) u (d b) *
        inducedGram p.κ (movingLaboratory p) (movingU p) (movingInv p) (d k) (d a) u from
        Finset.sum_congr rfl (fun k _=>congrArg _ (S a k))]

/-- The physical pullback of the actual material metric and the
uncomposed registered mark have precisely prescribed differentials.
A genuine collar diffeomorphism is represented by its inverse germ;
the theorem uses no assumed rule for differentiating pullback. -/
theorem original_actual_native_material_axial_cancellation
    (p : ChartParameters) (d : Fin 4→MovingInput) (e : Fin 4→MovingInput→L[ℝ]ℝ)
    (dy : MovingInput) (ψ Φ : MovingInput→MovingInput)
    (h : MovingInput→MaterialSmallMatrix) (m : MovingInput→ℝ)
    (ξ : MovingInput→Fin 4→ℝ) (W : MovingInput→MovingInput)
    (q : MovingInput) (i j : Fin 4)
    (hd : ∀ a b,e a (d b)= if a=b then 1 else 0)
    (hψ : DifferentiableAt ℝ ψ q) (hΦ : DifferentiableAt ℝ Φ (ψ q))
    (plane : RespectsMaterialCoordinatePlane ψ d e q)
    (inverse : Φ ∘ ψ =ᶠ[𝓝 q] id)
    (hξ : ∀ k,DifferentiableAt ℝ (fun x=>ξ x k) (ψ q))
    (hW : ∀ᶠ x in 𝓝 (ψ q),ContDiffAt ℝ ∞ W x ∧
      MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) x)
    (hAt : DifferentiableAt ℝ W q)
    (hMark : DifferentiableAt ℝ (movingActualMark p) (q,dy))
    (markResponse : nativeMaterialMarkResponse p dy W q=m q)
    (metricResponse : ∀ a b,materialMetricVariation p.κ (movingLaboratory p) (movingU p) (movingInv p)
      (nativeMaterialAmbientDirection p W) (d a) (d b) (ψ q) =
      actualMaterialTensorPullback Φ d e h (ψ q) a b+
        actualMaterialLieMetric p.κ (movingLaboratory p) (movingU p) (movingInv p) d ξ a b (ψ q)) :
    HasDerivAt (fun t=>actualMaterialTensorPullback (materialAxialRetreat d ξ t ∘ ψ) d e
      (fun x=>nativeMaterialVariationMetric p d W (t,x)) q i j) (h q i j) 0 ∧
    HasDerivAt (fun t=>nativeMaterialVariationMark p dy W (t,q)) (m q) 0 := by
  let G := nativeMaterialVariationMetric p d W
  let r := fun x=>Matrix.of fun a b=>materialMetricVariation p.κ (movingLaboratory p) (movingU p)
    (movingInv p) (nativeMaterialAmbientDirection p W) (d a) (d b) x
  have gD (a b : Fin 4) : DifferentiableAt ℝ (fun x=>G x a b) (0,ψ q) :=
    (original_actual_native_variation_metric_smooth p d hW.self_of_nhds.1 hW.self_of_nhds.2 a b).differentiableAt
      (by simp)
  have gM (a b : Fin 4) : HasDerivAt (fun t=>G (t,ψ q) a b) (r (ψ q) a b) 0 :=
    original_actual_native_variation_metric_derivative p d hW a b
  have D := original_actual_material_retreat_pullback_along_axial_map G r ψ d e ξ q i j hd hψ plane hξ gD gM
  have hit : (Matrix.of fun a b=>r (ψ q) a b-materialNativeLie (fun y=>G (0,y)) d ξ (ψ q) a b) =
      actualMaterialTensorPullback Φ d e h (ψ q) := by
    ext a b
    change materialMetricVariation p.κ (movingLaboratory p) (movingU p) (movingInv p)
        (nativeMaterialAmbientDirection p W) (d a) (d b) (ψ q) -
      materialNativeLie (fun y=>G (0,y)) d ξ (ψ q) a b=_
    rw [metricResponse,original_native_curve_lie_identity p d W ξ (ψ q) hW a b,add_sub_cancel_right]
  have H : actualMaterialTensorPullback ψ d e
      (fun x=>Matrix.of fun a b=>r x a b-materialNativeLie (fun y=>G (0,y)) d ξ x a b) q i j=h q i j := by
    have J := congrArg (fun M : MaterialSmallMatrix=>
      ∑ a,∑ b,(actualMaterialCoordinateJacobian ψ d e q a i*
        actualMaterialCoordinateJacobian ψ d e q b j)*M a b) hit
    have K := congrArg (fun a : MaterialSmallMatrix=>a i j)
      (original_actual_material_inverse_pullbacks ψ Φ d e h q hd hψ hΦ plane inverse)
    exact J.trans K
  rw [H] at D
  exact ⟨D,markResponse ▸ original_actual_native_variation_mark_derivative p dy hAt hMark⟩

#print axioms original_actual_native_material_axial_cancellation
end SAQG.Sections.Gravity.MaterialGramConnection
