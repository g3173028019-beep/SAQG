import Gravity.Section08ActualLorentzFrameReadback

/-! The actual frozen normalization can be chosen as close to the
identity as the original causal shape margins require, by shrinking
one master neighborhood; the tolerance is not tied to mesh level. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar Matrix
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 700

theorem actual_local_metric_frame_at_arbitrary_small_tolerance (τ : ℝ) (τ0 : 0<τ) :
    ∀ᶠ A : Matrix4 in 𝓝 backgroundGram, Aᵀ=A →
      ∃ J : Coord≃L[ℝ]Coord, chartPullbackEdgeMetric (J : Coord→L[ℝ]Coord) flatPairContinuous=coordinateEdgeMetric A ∧
        ‖(J : Coord→L[ℝ]Coord)-ContinuousLinearMap.id ℝ Coord‖≤τ ∧
        ‖(J : Coord→L[ℝ]Coord)‖≤1+τ := by
  have Bsym : backgroundGramᵀ=backgroundGram := by
    ext i j
    change backgroundGram j i=backgroundGram i j
    rw [backgroundGram_apply,backgroundGram_apply]
    exact flatPair_comm _ _
  have Binv : IsUnit backgroundGram.det := isUnit_iff_ne_zero.mpr (by rw [backgroundGram_det]; norm_num)
  obtain ⟨N,cn,NB,ne⟩ := actual_smooth_near_identity_Lorentz_normalizing_frame backgroundGram Bsym Binv
  have nc : ∀ i : Fin 4,∀ j : Fin 4,∀ᶠ A in 𝓝 backgroundGram,
      |N A i j - (1:Matrix4) i j| < (τ/4) := by
    intro i j
    have E : ContinuousAt (fun A : Matrix4=>|N A i j-(1:Matrix4) i j|) backgroundGram :=
      ((((continuous_apply j).comp (continuous_apply i)).continuousAt.comp cn.continuousAt).sub continuousAt_const).abs
    refine E.preimage_mem_nhds (t:=Iio (τ/4)) (isOpen_Iio.mem_nhds ?_)
    rw [mem_Iio,NB,sub_self,abs_zero]
    positivity
  have en : ∀ᶠ A in 𝓝 backgroundGram,∀ i : Fin 4,∀ j : Fin 4,
      |N A i j - (1:Matrix4) i j| < (τ/4) := by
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
  have hJ : ‖(J : Coord→L[ℝ]Coord)-Id‖≤τ := by
    apply ContinuousLinearMap.opNorm_le_bound _ τ0.le
    intro v
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤τ*‖v‖)).2
    intro i
    have h : ((J : Coord→L[ℝ]Coord)-Id) v i=∑ j:Fin 4,(N A i j-(1:Matrix4) i j)*v j := by
      change (N A *ᵥ v) i-v i=_
      have hOne : v i=((1:Matrix4) *ᵥ v) i := congrFun (Matrix.one_mulVec v).symm i
      rw [hOne]
      simp only [mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib]
    rw [h]
    calc
      _≤∑ j : Fin 4,‖(N A i j-(1:Matrix4) i j)*v j‖ := norm_sum_le _ _
      _≤∑ _ : Fin 4,(τ/4)*‖v‖ := by
        refine Finset.sum_le_sum fun j _=>?_
        rw [norm_mul,Real.norm_eq_abs (N A i j-(1:Matrix4) i j)]
        exact mul_le_mul (E i j).le (norm_le_pi_norm v j) (norm_nonneg _) (by positivity)
      _=_ := by simp; ring
  refine ⟨J,C.symm,hJ,?_⟩
  have H := (norm_add_le ((J : Coord→L[ℝ]Coord)-Id) Id).trans
    (add_le_add hJ (le_of_eq (ContinuousLinearMap.norm_id (𝕜:=ℝ) (E:=Coord))))
  simpa only [sub_add_cancel,add_comm τ 1] using H

#print axioms actual_local_metric_frame_at_arbitrary_small_tolerance
end
end SAQG.Sections.Gravity.ReggeInterpolation
