import Foundation.WessZuminoExactFormBox

/-! Converting a genuine Euclidean vector potential into its
contraction with the oriented coordinate volume form. The equality
d(ι_V vol) = (div V) vol is derived in Mathlib's exterior derivative,
with the induced two-coordinate face orientation checked. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

abbrev WZSpace2 := Fin 2 → ℝ

noncomputable def wzPlaneArea : WZSpace2 [⋀^Fin 2]→L[ℝ] ℝ := by
  let b := Pi.basisFun ℝ (Fin 2)
  refine b.det.mkContinuous 2 (fun m => ?_)
  rw [Module.Basis.det_apply,Matrix.det_fin_two,Fin.prod_univ_two]
  simp only [b,Module.Basis.toMatrix_apply,Pi.basisFun_repr]
  have h1 : ‖m 0 0 * m 1 1‖ ≤ ‖m 0‖ * ‖m 1‖ := by
    rw [norm_mul]
    gcongr <;> apply norm_le_pi_norm
  have h2 : ‖m 1 0 * m 0 1‖ ≤ ‖m 1‖ * ‖m 0‖ := by
    rw [norm_mul]
    gcongr <;> apply norm_le_pi_norm
  calc
    _ ≤ ‖m 0 0 * m 1 1‖ + ‖m 1 0 * m 0 1‖ := norm_sub_le _ _
    _ ≤ ‖m 0‖ * ‖m 1‖ + ‖m 1‖ * ‖m 0‖ := add_le_add h1 h2
    _ = _ := by ring

theorem wzPlaneArea_apply (m : Fin 2 → WZSpace2) :
    wzPlaneArea m = m 0 0 * m 1 1 - m 1 0 * m 0 1 := by
  unfold wzPlaneArea
  rw [AlternatingMap.coe_mkContinuous,Module.Basis.det_apply,Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply,Pi.basisFun_repr]

noncomputable def wzPlaneDelete (i : Fin 3) : Space3 →L[ℝ] WZSpace2 :=
  ContinuousLinearMap.pi (fun k => ContinuousLinearMap.proj (i.succAbove k))

noncomputable def wzCoordinateArea (i : Fin 3) : Space3 [⋀^Fin 2]→L[ℝ] ℝ :=
  wzPlaneArea.compContinuousLinearMap (wzPlaneDelete i)

theorem wzCoordinateArea_on_face (i j : Fin 3) :
    wzCoordinateArea i (j.removeNth spaceBasis) = if i = j then 1 else 0 := by
  change wzPlaneArea (fun k => wzPlaneDelete i (spaceBasis (j.succAbove k))) = _
  rw [wzPlaneArea_apply]
  change (spaceBasis (j.succAbove 0) (i.succAbove 0)) *
      (spaceBasis (j.succAbove 1) (i.succAbove 1)) -
    (spaceBasis (j.succAbove 1) (i.succAbove 0)) *
      (spaceBasis (j.succAbove 0) (i.succAbove 1)) = _
  fin_cases i <;> fin_cases j <;> norm_num [spaceBasis,Pi.single_apply,Fin.succAbove,Fin.castSucc]

noncomputable def wzDivergenceTwoForm (V : Fin 3 → Space3 → ℝ) : WZTwoForm :=
  fun x => ∑ i : Fin 3, (((-1:ℝ)^i.val) • V i x) • wzCoordinateArea i

theorem wzDivergenceTwoForm_contDiff (V : Fin 3 → Space3 → ℝ)
    (hV : ∀ i, ContDiff ℝ 1 (V i)) : ContDiff ℝ 1 (wzDivergenceTwoForm V) := by
  have h (i : Fin 3) :
      ContDiff ℝ 1 (fun x => (((-1:ℝ)^i.val) • V i x) • wzCoordinateArea i) :=
    ((hV i).const_smul ((-1:ℝ)^i.val)).smul_const _
  have he : wzDivergenceTwoForm V = fun x =>
      (((-1:ℝ)^(0:Fin 3).val) • V 0 x) • wzCoordinateArea 0 +
      (((-1:ℝ)^(1:Fin 3).val) • V 1 x) • wzCoordinateArea 1 +
      (((-1:ℝ)^(2:Fin 3).val) • V 2 x) • wzCoordinateArea 2 := by
    funext x
    unfold wzDivergenceTwoForm
    rw [Fin.sum_univ_three]
  rw [he]
  exact ((h 0).add (h 1)).add (h 2)

theorem wzDivergenceTwoForm_face (V : Fin 3 → Space3 → ℝ) (j : Fin 3) :
    wzTwoFormFaceComponent (wzDivergenceTwoForm V) j = V j := by
  funext x
  have hApp (i : Fin 3) := wzCoordinateArea_on_face i j
  have he : wzDivergenceTwoForm V x (j.removeNth spaceBasis) = (-1:ℝ)^j.val • V j x := by
    change ContinuousAlternatingMap.apply ℝ Space3 ℝ (j.removeNth spaceBasis)
      (∑ i : Fin 3, (((-1:ℝ)^i.val) • V i x) • wzCoordinateArea i) = _
    rw [map_sum]
    simp [hApp,smul_eq_mul,Finset.sum_ite_eq',eq_comm]
  rw [wzTwoFormFaceComponent,he,smul_smul]
  fin_cases j <;> norm_num

theorem wzDivergenceTwoForm_extDeriv (V : Fin 3 → Space3 → ℝ)
    (hV : ∀ i, ContDiff ℝ 1 (V i)) (x : Space3) :
    extDeriv (wzDivergenceTwoForm V) x spaceBasis =
      ∑ i : Fin 3, fderiv ℝ (V i) x (spaceBasis i) := by
  rw [wzExactForm_density_is_divergence _ (wzDivergenceTwoForm_contDiff V hV)]
  simp_rw [wzDivergenceTwoForm_face]

end SAQG.Foundation.WessZumino
