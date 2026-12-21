import Foundation.WessZuminoSU2RegularLocalization
import Foundation.WessZuminoCartanJacobian

/-! The actual finite-cycle SU(2) matrix Cartan density is the signed
Jacobian pullback of the genuine stereographic matrix Cartan density
on the open interior simplex and punctured chart. Equality of
derivatives follows from actual local agreement of the two maps. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
open Set Filter
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

noncomputable def su2StereoField : SmoothSU3 Space3 :=
  ⟨su2StereoInv,su2StereoInv_contDiff 2,(fun x => (su2StereoInv_in_fiber x).1)⟩

noncomputable def su2StereoCartanDensity (z : Space3) : ℝ :=
  (cubeDensity su2StereoField (spaceBasis 0) (spaceBasis 1) (spaceBasis 2) z).re

theorem su2StereoCartanDensity_contDiff : ContDiff ℝ 1 su2StereoCartanDensity :=
  Complex.reCLM.contDiff.comp (cubeDensity_contDiff_one su2StereoField _ _ _)

theorem su2ActualCartan_jacobian_on_simplex (U : SmoothSU3 Space3)
    (hN : ∀ x ∈ wzClosedSimplex3, su3LastColumn (U.field x) = su3North)
    (x : Space3) (hx : x ∈ wzOpenSimplex3) (hD : x ∈ su2RegularChartDomain U) :
    (cubeDensity U (spaceBasis 0) (spaceBasis 1) (spaceBasis 2) x).re =
      (fderiv ℝ (su2RegularChartMap U) x).det*su2StereoCartanDensity (su2RegularChartMap U x) := by
  let f := su2RegularChartMap U
  let L := fderiv ℝ f x
  have hCl (z : Space3) (hz : z ∈ wzOpenSimplex3) : z ∈ wzClosedSimplex3 :=
    ⟨fun i => (hz.1 i).le,hz.2.le⟩
  have hO : IsOpen (wzOpenSimplex3 ∩ su2RegularChartDomain U) :=
    wzOpenSimplex3_isOpen.inter (su2RegularChartDomain_open U)
  have heq : (su2StereoInv ∘ f) =ᶠ[𝓝 x] U.field :=
    Filter.eventually_of_mem (hO.mem_nhds ⟨hx,hD⟩) fun z hz =>
      su2RegularChartMap_northOn U z hz.2 (hN z (hCl z hz.1))
  have hAt : ContDiffAt ℝ 2 f x :=
    (su2RegularChartMap_smooth U).contDiffAt ((su2RegularChartDomain_open U).mem_nhds hD)
  have hfx : HasFDerivAt f L x := (hAt.differentiableAt (by decide)).hasFDerivAt
  have hinv := ((su2StereoInv_contDiff 2).differentiable (by decide) (f x)).hasFDerivAt
  have hU := (hinv.comp x hfx).congr_of_eventuallyEq heq.symm
  have hD' := hU.fderiv
  have hE : su2StereoInv (f x) = U.field x := heq.self_of_nhds
  have hCur (v : Space3) : current U x v = current su2StereoField (f x) (L v) := by
    unfold current invField dM
    rw [hD']
    change star (U.field x)*fderiv ℝ su2StereoInv (f x) (L v) =
      star (su2StereoInv (f x))*fderiv ℝ su2StereoInv (f x) (L v)
    rw [hE]
  simp only [cubeDensity,hCur]
  exact wzActualCartan_real_on_jacobian su2StereoField L (f x)

end SAQG.Foundation.WessZumino
