import Gravity.Section08ActualNormalizedDensityPartition

/-! Uniform actual density witnesses from the common compact metric and
connection tube. The radius can shrink once for all normalized Lorentz
frames, and the Jacobian bound is fixed independently of cover size. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric MeasureTheory Matrix AffineStar GeodesicBVP
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem PhysicalGeodesicHistory.original_actual_uniform_density_registry
    (G : PhysicalGeodesicHistory R) (M : Set NormalChartParameters) (cm : IsCompact M)
    (hg : ContDiff ℝ 2 G.g) (hΓ : ContDiff ℝ 2 G.Γ) :
    ∃ Cvol≥0, ∃ r₀>0,
      ∀ (t : ℝ) (c : Coord), (t,c)∈M → ∀ J : Coord≃L[ℝ]Coord,
      ‖(J.symm : Coord→L[ℝ]Coord)‖≤2 →
      G.g (t,c)=chartPullbackEdgeMetric (J : Coord→L[ℝ]Coord) flatPairContinuous →
      ∀ (m D r τ : ℝ), 0<m → 0≤D → 0<r → r≤r₀ →
      (∀ v,(2*m)*‖v‖≤‖flatPairContinuous v‖) →
      ‖G.Γ (t,c)‖*r≤1/4 →
      ∀ X : ActualNormalizedLocalFields G t c J m D r τ,
      ∀ u : Coord→ℝ,ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u⊆ball c (r/4) →
      ∃ A : ActualDensityPartitionChart (historyCoordinateComponents G t) Cvol r 1536,
      A.g'=normalizedDensityComponents G t c J ∧ A.Ψ=X.Ξ ∧ A.A=ball c (r/4) ∧
      A.w=actualNormalChartTransportTest
        (ball (0:Coord) (r/2) ∩ (G.normalizedMasterChart t c J) ⁻¹' ball c (r/4))
        (G.normalizedMasterChart t c J) u ∧ A.sourceTest=u := by
  obtain ⟨K,K0,KB⟩ := G.normalizedMasterMetric_compact_bounds M cm hg hΓ
  obtain ⟨B,B0,BB⟩ := G.actual_normalized_master_uniform_axis_second M cm hg hΓ
  let Cvol := localActualDensityErrorConstant 2 K B (1/2000)
  let b := 768*(K+1)
  let r₀ := min 1 ((1/2000:ℝ)/b)
  have bpos : 0<b := by unfold b; positivity
  have C0 : 0≤Cvol := by unfold Cvol localActualDensityErrorConstant; positivity
  refine ⟨Cvol,C0,r₀,lt_min (by norm_num) (div_pos (by norm_num) bpos),?_⟩
  intro t c mc J ji Jmetric m D r τ hm D0 hr hrr low small X u Us Uc U
  obtain ⟨_,_,Mbound⟩ := KB (t,c) mc J ji Jmetric
  have R1 : r≤1 := hrr.trans (min_le_left _ _)
  have R2 : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right R1 hr.le]
  have fee : r*b≤(1/2000:ℝ) :=
    (le_div_iff₀ bpos).mp (hrr.trans (min_le_right _ _))
  have ff : 96*(2:ℝ)^3*K*r^2≤1/2000 := by
    calc
      _ = 768*K*r^2 := by ring
      _ ≤ 768*K*r := mul_le_mul_of_nonneg_left R2 (by positivity)
      _ ≤ b*r := mul_le_mul_of_nonneg_right (by unfold b; linarith only [K0]) hr.le
      _ ≤ 1/2000 := by simpa only [mul_comm b r] using fee
  have Ht : ContDiff ℝ 2 (fun x=>G.g (t,x)) := hg.comp (contDiff_const.prodMk contDiff_id)
  exact X.original_actual_density_partition_chart Ht hm D0 hr.le R1 low small ji K B K0 B0
    ff Mbound (BB (t,c) mc J ji) u Us Uc U

#print axioms PhysicalGeodesicHistory.original_actual_uniform_density_registry
end
end SAQG.Sections.Gravity.ReggeInterpolation
