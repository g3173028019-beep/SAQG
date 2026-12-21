import Gravity.Section08ActualNearIdentityLorentzFrame
import Gravity.Section08ActualDensityRechart

/-! Read the actual local matrix factor as an invertible real chart
map, with its genuine bilinear metric congruence and controlled
direct and inverse operator norms on a single master neighborhood. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar Matrix
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 700

def actualLorentzFrameLinear (A : Matrix4) (inv : IsUnit A.det) : Coord≃L[ℝ]Coord :=
  (LinearEquiv.ofLinearMap A.mulVecLin A⁻¹.mulVecLin
      (by rw [←Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv _ inv, Matrix.mulVecLin_one])
      (by rw [←Matrix.mulVecLin_mul, Matrix.nonsing_inv_mul _ inv, Matrix.mulVecLin_one])).toContinuousLinearEquiv

theorem actualLorentzFrameLinear_forward (A : Matrix4) (inv : IsUnit A.det) (v : Coord) :
    actualLorentzFrameLinear A inv v=A *ᵥ v := rfl

theorem actualLorentzFrameLinear_backward (A : Matrix4) (inv : IsUnit A.det) (v : Coord) :
    (actualLorentzFrameLinear A inv).symm v=A⁻¹ *ᵥ v := rfl

theorem actual_coordinate_bilinear_is_full (g : EdgeMetric Coord) :
    coordinateEdgeMetric (coordinateBilinMatrix (edgeMetricAsBilin g))=g := by
  ext u v
  rw [actual_edgeMetric_axis_polarization (coordinateEdgeMetric _),actual_edgeMetric_axis_polarization g]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  rw [coordinateEdgeMetric_basis]
  rfl

theorem actual_chart_matrix_congruence_is_metric (g : EdgeMetric Coord) (L : Coord→L[ℝ]Coord) :
    coordinateEdgeMetric ((coordinateTransitionMatrix L.toLinearMap)ᵀ*
      coordinateBilinMatrix (edgeMetricAsBilin g)*coordinateTransitionMatrix L.toLinearMap)=
        chartPullbackEdgeMetric L g := by
  have Q := coordinateBilinMatrix_chart
      (edgeMetricAsBilin (chartPullbackEdgeMetric L g)) (edgeMetricAsBilin g) L.toLinearMap
      (fun v w=>chartPullbackEdgeMetric_apply L g v w)
  rw [←Q,actual_coordinate_bilinear_is_full]

theorem actual_flat_gram_is_basis_matrix :
    coordinateBilinMatrix (edgeMetricAsBilin flatPairContinuous)=backgroundGram := by
  ext i j
  rw [backgroundGram_apply]
  rfl

theorem actual_local_metric_frame_in_master :
    ∀ᶠ A : Matrix4 in 𝓝 backgroundGram, Aᵀ=A →
      ∃ J : Coord≃L[ℝ]Coord, chartPullbackEdgeMetric (J : Coord→L[ℝ]Coord) flatPairContinuous=coordinateEdgeMetric A ∧
        ‖(J : Coord→L[ℝ]Coord)-ContinuousLinearMap.id ℝ Coord‖≤(1/2:ℝ) ∧
        ‖(J : Coord→L[ℝ]Coord)‖≤(3/2:ℝ) ∧ ‖(J.symm : Coord→L[ℝ]Coord)‖≤2 := by
  have Bsym : backgroundGramᵀ=backgroundGram := by
    ext i j
    change backgroundGram j i=backgroundGram i j
    rw [backgroundGram_apply,backgroundGram_apply]
    exact flatPair_comm _ _
  have Binv : IsUnit backgroundGram.det := isUnit_iff_ne_zero.mpr (by rw [backgroundGram_det]; norm_num)
  obtain ⟨N,cn,NB,ne⟩ := actual_smooth_near_identity_Lorentz_normalizing_frame backgroundGram Bsym Binv
  have nc : ∀ i : Fin 4,∀ j : Fin 4,∀ᶠ A in 𝓝 backgroundGram,
      |N A i j - (1:Matrix4) i j| < (1/8:ℝ) := by
    intro i j
    have E : ContinuousAt (fun A : Matrix4=>|N A i j-(1:Matrix4) i j|) backgroundGram :=
      ((((continuous_apply j).comp (continuous_apply i)).continuousAt.comp cn.continuousAt).sub continuousAt_const).abs
    refine E.preimage_mem_nhds (t:=Iio (1/8:ℝ)) (isOpen_Iio.mem_nhds ?_)
    rw [mem_Iio,NB,sub_self,abs_zero]
    norm_num
  have en : ∀ᶠ A in 𝓝 backgroundGram,∀ i : Fin 4,∀ j : Fin 4,
      |N A i j - (1:Matrix4) i j| < (1/8:ℝ) := by
    simpa only [Filter.eventually_all] using nc
  filter_upwards [ne,en] with A F E s
  obtain ⟨Nd,Nc⟩ := F s
  let J := actualLorentzFrameLinear (N A) (isUnit_iff_ne_zero.mpr Nd)
  have jm : coordinateTransitionMatrix (J : Coord→L[ℝ]Coord).toLinearMap=N A := by
    rw [coordinateTransitionMatrix_exact_basis]
    change (N A).mulVecLin.toMatrix'=N A
    exact Matrix.toMatrix'_mulVecLin _
  have C := actual_chart_matrix_congruence_is_metric flatPairContinuous (J : Coord→L[ℝ]Coord)
  rw [jm,actual_flat_gram_is_basis_matrix,Nc] at C
  let Id : Coord→L[ℝ]Coord := ContinuousLinearMap.id ℝ Coord
  have hJ : ‖(J : Coord→L[ℝ]Coord)-Id‖≤(1/2:ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤(1/2:ℝ)*‖v‖)).2
    intro i
    have h : ((J : Coord→L[ℝ]Coord)-Id) v i=∑ j:Fin 4,(N A i j-(1:Matrix4) i j)*v j := by
      change (N A *ᵥ v) i-v i=_
      have hOne : v i=((1:Matrix4) *ᵥ v) i := congrFun (Matrix.one_mulVec v).symm i
      rw [hOne]
      simp only [mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib]
    rw [h]
    calc
      _≤∑ j : Fin 4,‖(N A i j-(1:Matrix4) i j)*v j‖ := norm_sum_le _ _
      _≤∑ _ : Fin 4,(1/8:ℝ)*‖v‖ := by
        refine Finset.sum_le_sum fun j _=>?_
        rw [norm_mul,Real.norm_eq_abs (N A i j-(1:Matrix4) i j)]
        exact mul_le_mul (E i j).le (norm_le_pi_norm v j) (norm_nonneg _) (by norm_num)
      _=_ := by simp; ring
  refine ⟨J,C.symm,hJ,?_,?_⟩
  · have H := (norm_add_le ((J : Coord→L[ℝ]Coord)-Id) Id).trans (add_le_add hJ (le_of_eq (ContinuousLinearMap.norm_id (𝕜:=ℝ) (E:=Coord))))
    simpa only [sub_add_cancel,show (1/2:ℝ)+1=3/2 by norm_num] using H
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    let u := J.symm v
    have R : u=J u-(((J : Coord→L[ℝ]Coord)-Id) u) := by
      change u=J u-(J u-u)
      abel
    have L := (norm_sub_le (J u) (((J : Coord→L[ℝ]Coord)-Id) u)).trans
      (add_le_add le_rfl ((((J : Coord→L[ℝ]Coord)-Id).le_opNorm u).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))))
    rw [←R,show J u=v from J.apply_symm_apply v] at L
    change ‖u‖≤2*‖v‖
    linarith only [L]

#print axioms actualLorentzFrameLinear_forward
#print axioms actualLorentzFrameLinear_backward
#print axioms actual_coordinate_bilinear_is_full
#print axioms actual_chart_matrix_congruence_is_metric
#print axioms actual_flat_gram_is_basis_matrix
#print axioms actual_local_metric_frame_in_master
end
end SAQG.Sections.Gravity.ReggeInterpolation
