import Gravity.Section08ActualSmallLorentzFrame
import Gravity.Section08ActualNormalizedLocalData

/-! Near one true inertial master center, the continuously varying
physical metric automatically has frozen local Lorentz frames with
the small tolerance needed by the original strict mesh. Invertibility
and inverse operator norm are consequences, not extra field inputs. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Matrix AffineStar GeodesicBVP
open scoped Topology ContDiff Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 680

theorem actual_small_coordinate_frame_inverse_operator_bound (J : Coord≃L[ℝ]Coord)
    (h : ‖(J : Coord→L[ℝ]Coord)-ContinuousLinearMap.id ℝ Coord‖≤(1/2:ℝ)) :
    ‖(J.symm : Coord→L[ℝ]Coord)‖≤2 := by
  let Id : Coord→L[ℝ]Coord := ContinuousLinearMap.id ℝ Coord
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  let u := J.symm v
  have R : u=J u-(((J : Coord→L[ℝ]Coord)-Id) u) := by
    change u=J u-(J u-u)
    abel
  have L := (norm_sub_le (J u) (((J : Coord→L[ℝ]Coord)-Id) u)).trans
     (add_le_add le_rfl ((((J : Coord→L[ℝ]Coord)-Id).le_opNorm u).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))))
  rw [←R,show J u=v from J.apply_symm_apply v] at L
  change ‖u‖≤2*‖v‖
  linarith only [L]

theorem original_actual_metric_has_small_frames_in_master_neighborhood
    {P : Type} [TopologicalSpace P] (g : P→EdgeMetric Coord) (p₀ : P)
    (c : Continuous g) (center : g p₀=flatPairContinuous)
    (sym : ∀ p u v,g p u v=g p v u) (τ : ℝ) (τp : 0<τ) (τsmall : τ≤1/2) :
    ∃ W : Set P,IsOpen W ∧ p₀∈W ∧ ∀ p∈W,
      ∃ J : Coord≃L[ℝ]Coord,
        ‖(J : Coord→L[ℝ]Coord)-ContinuousLinearMap.id ℝ Coord‖≤τ ∧
        ‖(J : Coord→L[ℝ]Coord)‖≤3/2 ∧ ‖(J.symm : Coord→L[ℝ]Coord)‖≤2 ∧
        g p=chartPullbackEdgeMetric (J : Coord→L[ℝ]Coord) flatPairContinuous := by
  let A : P→Matrix4 := fun p=>coordinateBilinMatrix (edgeMetricAsBilin (g p))
  have cA : Continuous A := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun p=>g p (axis i) (axis j))
    exact (c.clm_apply continuous_const).clm_apply continuous_const
  have A0 : A p₀=backgroundGram := by
    unfold A
    rw [center,actual_flat_gram_is_basis_matrix]
  have F := actual_local_metric_frame_at_arbitrary_small_tolerance τ τp
  have W : ∀ᶠ p in 𝓝 p₀,∃ J : Coord≃L[ℝ]Coord,
      chartPullbackEdgeMetric (J : Coord→L[ℝ]Coord) flatPairContinuous=coordinateEdgeMetric (A p) ∧
      ‖(J : Coord→L[ℝ]Coord)-ContinuousLinearMap.id ℝ Coord‖≤τ ∧ ‖(J : Coord→L[ℝ]Coord)‖≤1+τ := by
    have T : Tendsto A (𝓝 p₀) (𝓝 backgroundGram) := A0 ▸ cA.continuousAt
    filter_upwards [T.eventually F] with p hp
    apply hp
    ext i j
    change g p (axis j) (axis i)=g p (axis i) (axis j)
    exact sym p _ _
  obtain ⟨U,subset,op,mem⟩ := mem_nhds_iff.mp W
  refine ⟨U,op,mem,?_⟩
  intro p hp
  obtain ⟨J,e,near,j⟩ := subset hp
  refine ⟨J,near,j.trans (by linarith only [τsmall]),actual_small_coordinate_frame_inverse_operator_bound J (near.trans τsmall),?_⟩
  exact ((actual_coordinate_bilinear_is_full (g p)).symm).trans e.symm

#print axioms actual_small_coordinate_frame_inverse_operator_bound
#print axioms original_actual_metric_has_small_frames_in_master_neighborhood
end
end SAQG.Sections.Gravity.ReggeInterpolation
