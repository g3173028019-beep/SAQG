import Gravity.Section08ActualPartialChartLinearWeak
import Gravity.ReggeAdaptiveSampledLimit

/-! True chart-image samples replace full chart triangle integration
on the actual complete active stars. Quintic local error is packed
by the original owner cells, so a global target halo registry is
neither assumed nor constructed. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology Function ContDiff
noncomputable section
set_option maxHeartbeats 2400000

def actualQuadTrueSampleConst (Lt K D E : ℝ) : ℝ :=
  2*K*Lt*(D+E)*(‖flatPairContinuous‖*D^2*(volume : Measure (Ref 2)).real (solid 2))

theorem actual_partial_triangle_measure_to_true_sample
    (P : ProperParam 2) (φ : Coord→ℝ) (hφ : Continuous φ) (v : Ref 2) (hv : v∈solid 2)
    (y : Coord) (a Lt K D E θ : ℝ) (ha : 0≤a) (hLt : 0≤Lt) (hK : 0≤K) (hD : 0≤D) (hE : 0≤E)
    (lip : ∀ x y,|φ x-φ y|≤Lt*‖x-y‖) (geom : ‖P.tangent‖≤D*a)
    (sample : ‖P.embed v-y‖≤E*a) (defect : |θ|≤K*a^2) :
    |2*θ*φ y*P.properArea-2*θ*(∫ x,φ x ∂P.measure)|≤actualQuadTrueSampleConst Lt K D E*a^5 := by
  let M := ‖flatPairContinuous‖*D^2*(volume : Measure (Ref 2)).real (solid 2)
  have A : P.properArea≤M*a^2 := by
    have e := P.area_tangent_bound
    calc
      _≤(‖flatPairContinuous‖*(D*a)^2)*(volume : Measure (Ref 2)).real (solid 2) := by
        exact e.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) geom _) (ContinuousLinearMap.opNorm_nonneg _)) (by positivity))
      _=_ := by unfold M; ring
  have e0 := P.sample_error φ hφ v hv Lt hLt lip
  have e1 : |φ y-φ (P.embed v)|≤Lt*(E*a) := by
    rw [abs_sub_comm]
    exact (lip (P.embed v) y).trans (mul_le_mul_of_nonneg_left sample hLt)
  have Q : |φ y*P.properArea-(∫ x,φ x ∂P.measure)|≤Lt*(D+E)*a*(M*a^2) := by
    have B : |φ (P.embed v)*P.properArea-(∫ x,φ x ∂P.measure)|≤(Lt*(D*a))*(M*a^2) := by
      rw [abs_sub_comm]
      exact e0.trans (mul_le_mul (mul_le_mul_of_nonneg_left geom hLt) A P.properArea_nonnegative (by positivity))
    have V : |(φ y-φ (P.embed v))*P.properArea|≤(Lt*(E*a))*(M*a^2) := by
      rw [abs_mul,abs_of_nonneg P.properArea_nonnegative]
      exact mul_le_mul e1 A P.properArea_nonnegative (by positivity)
    have R : φ y*P.properArea-(∫ x,φ x ∂P.measure)=
        (φ y-φ (P.embed v))*P.properArea+(φ (P.embed v)*P.properArea-(∫ x,φ x ∂P.measure)) := by ring
    rw [R]
    exact ((abs_add_le _ _).trans (add_le_add V B)).trans_eq (by ring)
  rw [show 2*θ*φ y*P.properArea-2*θ*(∫ x,φ x ∂P.measure)=
    2*(θ*(φ y*P.properArea-(∫ x,φ x ∂P.measure))) by ring,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul defect Q (abs_nonneg _) (by positivity)) (by norm_num)).trans_eq
    (by unfold actualQuadTrueSampleConst M; ring)

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem original_actual_partial_chart_quadrature_error
    [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)] [∀ n,Fintype (H n)]
    (n : ℕ) (K : Q n→Prop) [Fintype {h : H n // OriginalFullStarRetained R n K h}]
    (Ψ : Coord→Coord) (P : ActualOrientedLocalMesh R n K Ψ)
    (p : Coord→EdgeMetric Coord) (φ : Coord→ℝ) (hφ : Continuous φ)
    (z : ∀ n,H n→Ref 2) (Lt C B D E A : ℝ)
    (hLt : 0≤Lt) (hC : 0≤C) (hB : 0≤B) (hD : 0≤D) (hE : 0≤E) (hA : 0≤A)
    (lip : ∀ x y,|φ x-φ y|≤Lt*‖x-y‖)
    (cellSize : ∀ q,(R.cell n q).S.h≤A)
    (shape : ∀ q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (U : Set Coord) (hU : IsCompact U) (scope : R.domain n⊆U)
    (hz : ∀ h,z n h∈solid 2)
    (geom : ∀ h : {h : H n // OriginalFullStarRetained R n K h},
      ‖(actual_charted_closed_star_plane (R.registry n)
        (fun t=>K ((R.face n).occurrence (.inl (t,true))).1 ∧ K ((R.face n).occurrence (.inl (t,false))).1)
        (P.facePath 1) h.1 h.2).triangle.tangent‖≤D*((R.registry n).localHingeScale h.1))
    (sample : ∀ h : {h : H n // OriginalFullStarRetained R n K h},
      ‖(actual_charted_closed_star_plane (R.registry n)
        (fun t=>K ((R.face n).occurrence (.inl (t,true))).1 ∧ K ((R.face n).occurrence (.inl (t,false))).1)
        (P.facePath 1) h.1 h.2).triangle.embed (z n h.1)-Ψ (R.hingeSample z n h.1)‖≤
        E*((R.registry n).localHingeScale h.1))
    (defect : ∀ h,|P.activeChartDefect 1 p h|≤B*((R.registry n).localHingeScale h.1)^2) :
    let V := {h : H n // OriginalFullStarRetained R n K h}
    let H' := fun h : V=>(actual_charted_closed_star_plane (R.registry n)
      (fun t=>K ((R.face n).occurrence (.inl (t,true))).1 ∧ K ((R.face n).occurrence (.inl (t,false))).1)
      (P.facePath 1) h.1 h.2).triangle
    |(∑ h : V,2*P.activeChartDefect 1 p h*φ (Ψ (R.hingeSample z n h.1))*(H' h).properArea)-
      (∑ h : V,2*P.activeChartDefect 1 p h*(∫ x,φ x ∂(H' h).measure))|≤
      actualQuadTrueSampleConst Lt B D E*(A*(physicalAdaptiveCountConstant C*(volume : Measure Coord).real U)) := by
  classical
  intro V H'
  let a := (R.registry n).localHingeScale
  let M := actualQuadTrueSampleConst Lt B D E
  have M0 : 0≤M := by unfold M actualQuadTrueSampleConst; positivity
  have h5 := (physical_registered_adaptive_four_five (R.registry n) (R.face n)
    (R.interiors_disjoint n) A C hA hC cellSize shape).2
  have hV := measureReal_mono scope (hU.measure_lt_top (μ:=(volume : Measure Coord))).ne
  have hsub : (∑ h : V,(a h.1)^5)≤∑ h : H n,(a h)^5 := by
    let e : V↪H n := ⟨fun h=>h.1,fun _ _ E=>Subtype.ext E⟩
    have H : (∑ h : V,(a h.1)^5)=∑ h ∈ (Finset.univ : Finset V).map e,(a h)^5 := by
      rw [Finset.sum_map]
      rfl
    rw [H]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun h _ _=>pow_nonneg ((R.registry n).localHingeScale_pos h).le _)
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _≤∑ h : V,M*(a h.1)^5 := Finset.sum_le_sum (fun h _=>actual_partial_triangle_measure_to_true_sample
      (H' h) φ hφ (z n h.1) (hz _) _ (a h.1) Lt B D E _ ((R.registry n).localHingeScale_pos h.1).le
      hLt hB hD hE lip (geom h) (sample h) (defect h))
    _=M*(∑ h : V,(a h.1)^5) := by rw [Finset.mul_sum]
    _≤M*(∑ h : H n,(a h)^5) := mul_le_mul_of_nonneg_left hsub M0
    _≤M*(A*(physicalAdaptiveCountConstant C*(volume : Measure Coord).real (R.domain n))) :=
      mul_le_mul_of_nonneg_left h5 M0
    _≤_ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hV (physicalAdaptiveCountConstant_nonneg C)) hA) M0

#print axioms actual_partial_triangle_measure_to_true_sample
#print axioms original_actual_partial_chart_quadrature_error
end
end SAQG.Sections.Gravity.ReggeInterpolation
