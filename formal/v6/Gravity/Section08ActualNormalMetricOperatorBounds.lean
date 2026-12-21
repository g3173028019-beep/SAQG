import Gravity.ReggeUniformNormalMetricChart
import Gravity.Section08PhysicalChartConnection

/-! Upgrade the componentwise actual normal-coordinate estimates to
operator-norm estimates consumed by the geodesic and straight-moment
proofs. The Christoffel bound uses the genuinely nondegenerate
Lorentz bilinear operator, not positivity of the Lorentz metric. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar SimplexStokes GeodesicBVP
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 512

theorem actual_edgeMetric_axis_polarization (G : EdgeMetric Coord) (u v : Coord) :
    G u v=∑ i : Fin 4,∑ j : Fin 4,u i*v j*G (axis i) (axis j) := by
  calc
    _ = ∑ i : Fin 4,u i*G (axis i) v := by
      conv_lhs => rw [←axis_expansion_sum u,map_sum]
      change ContinuousLinearMap.apply ℝ ℝ v (∑ i : Fin 4,G (u i • axis i))=_
      simp only [map_sum,map_smul,ContinuousLinearMap.apply_apply,smul_eq_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => rw [←axis_expansion_sum v]
      simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _=>by ring

theorem actual_edgeMetric_le_of_all_coordinate_entries (G : EdgeMetric Coord) (C : ℝ) (hC : 0≤C)
    (H : ∀ i j,|G (axis i) (axis j)|≤C) : ‖G‖≤16*C := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have E := actual_edgeMetric_axis_polarization G u v
  have V (x : Coord) (i : Fin 4) : |x i|≤‖x‖ := by
    rw [←Real.norm_eq_abs]; exact norm_le_pi_norm _ _
  rw [E]
  calc
    _≤∑ i : Fin 4,∑ j : Fin 4,‖u i*v j*G (axis i) (axis j)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _=>norm_sum_le _ _)
    _≤∑ _ : Fin 4,∑ _ : Fin 4,‖u‖*‖v‖*C := by
      refine Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>?_
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul (V u i) (V v j) (abs_nonneg _) (norm_nonneg _))
        (H i j) (abs_nonneg _) (by positivity)
    _=_ := by simp; ring

theorem actual_edgeMetric_C_from_smooth_axis_entries
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : X→EdgeMetric Coord) (s : ℕ∞ω)
    (entries : ∀ i j : Fin 4,ContDiff ℝ s (fun x=>g x (axis i) (axis j))) : ContDiff ℝ s g := by
  let L : Fin 4→Coord→L[ℝ] ℝ := fun i=>ContinuousLinearMap.proj i
  let g₀ : X→EdgeMetric Coord := fun x=>∑ i : Fin 4,∑ j : Fin 4,
    (L i).smulRight ((L j).smulRight (g x (axis i) (axis j)))
  have C : ContDiff ℝ s g₀ := by
    apply ContDiff.sum
    intro i _
    apply ContDiff.sum
    intro j _
    exact (contDiff_const (c:=L i)).smulRight ((contDiff_const (c:=L j)).smulRight (entries i j))
  have E : g=g₀ := by
    funext x
    ext u v
    rw [actual_edgeMetric_axis_polarization (g x) u v]
    change _=(ContinuousLinearMap.apply ℝ ℝ v) (ContinuousLinearMap.apply ℝ (Coord→L[ℝ] ℝ) u
      (∑ i : Fin 4,∑ j : Fin 4,(L i).smulRight ((L j).smulRight (g x (axis i) (axis j)))))
    simp only [map_sum,ContinuousLinearMap.apply_apply,ContinuousLinearMap.smulRight_apply]
    refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
    change _=u i*(v j*g x (axis i) (axis j))
    ring
  rw [E]
  exact C

theorem actual_edgeMetric_component_derivative_read
    (g : Coord→EdgeMetric Coord) (x v : Coord) (u w : Coord) (H : DifferentiableAt ℝ g x) :
    (fderiv ℝ g x v) u w=fderiv ℝ (fun y=>g y u w) x v := by
  let V := (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (Coord→L[ℝ] ℝ) u)
  have e : V ∘ g=(fun y=>g y u w) := rfl
  have D := V.hasFDerivAt.comp x H.hasFDerivAt
  have dd := congrArg (fun L : Coord→L[ℝ] ℝ=>L v) D.fderiv
  rw [e] at dd
  exact dd.symm

theorem PhysicalGeodesicHistory.actual_normal_metric_uniform_operator_bounds
    {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
    (G : PhysicalGeodesicHistory R) (K : Set NormalChartParameters) (hK : IsCompact K)
    (hg : ContDiff ℝ 2 G.g) (hΓ : ContDiff ℝ 2 G.Γ) :
    ∃ D≥0,∀ p∈K,∀ x∈closedBall (0:Coord) 1,
      let g := G.quadraticPullback p.1 p.2
      ‖g x-G.g p‖≤D*‖x‖^2 ∧ ∀ v,‖(fderiv ℝ g x) v‖≤D*‖x‖*‖v‖ := by
  obtain ⟨C,hC,H⟩ := G.quadraticPullback_uniform_compact_parameters K hK hg hΓ
  refine ⟨16*C,by positivity,?_⟩
  intro p hp x hx g
  have F : ContDiff ℝ 1 g := by
    apply actual_edgeMetric_C_from_smooth_axis_entries
    intro i j
    exact ((G.quadraticPullback_joint_component_C2 (axis i) (axis j) hg hΓ).of_le (by norm_num)).comp
      (contDiff_const.prodMk contDiff_id)
  have Gx : DifferentiableAt ℝ g x := (F.differentiable (by norm_num)).differentiableAt
  constructor
  · have E := actual_edgeMetric_le_of_all_coordinate_entries (g x-G.g p) (C*‖x‖^2) (by positivity) (fun i j=>(H p hp x hx i j).1)
    exact E.trans_eq (by ring)
  · intro v
    have E := actual_edgeMetric_le_of_all_coordinate_entries (fderiv ℝ g x v) (C*‖x‖*‖v‖) (by positivity) (fun i j=>by
      rw [actual_edgeMetric_component_derivative_read g x v _ _ Gx,←Real.norm_eq_abs]
      exact ((fderiv ℝ (fun y=>g y (axis i) (axis j)) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (H p hp x hx i j).2 (norm_nonneg _)))
    exact E.trans_eq (by ring)

theorem actual_normal_Koszul_connection_operator_bound
    (g : Coord→EdgeMetric Coord) (Γ : Coord→Connection Coord) (x : Coord) (m D : ℝ)
    (hm : 0<m) (hD : 0≤D) (hg : ∀ v,‖(fderiv ℝ g x) v‖≤D*‖v‖)
    (hLower : ∀ v,m*‖v‖≤‖g x v‖) (K : MetricKoszulAt g Γ x) :
    ‖Γ x‖≤(3*D)/(2*m) := by
  have D₁ (u v w : Coord) : |fderiv ℝ g x u v w|≤D*‖u‖*‖v‖*‖w‖ := by
    rw [←Real.norm_eq_abs]
    exact (((fderiv ℝ g x u v).le_opNorm w).trans (mul_le_mul_of_nonneg_right
      (((fderiv ℝ g x u).le_opNorm v).trans (mul_le_mul_of_nonneg_right
        (hg u) (norm_nonneg _)))
        (norm_nonneg _)))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have E : ‖g x (Γ x u v)‖≤((3*D)/2)*‖u‖*‖v‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    rw [Real.norm_eq_abs]
    have J := congrArg abs (K u v w)
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at J
    have S := ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add (D₁ u v w) (D₁ v u w)) (D₁ w u v))
    rw [←J] at S
    nlinarith only [S]
  have Z := (hLower (Γ x u v)).trans E
  have H : ‖Γ x u v‖≤(((3*D)/2)*‖u‖*‖v‖)/m := (le_div_iff₀ hm).2 (by nlinarith only [Z])
  exact H.trans_eq (by ring)

#print axioms actual_edgeMetric_axis_polarization
#print axioms actual_edgeMetric_le_of_all_coordinate_entries
#print axioms actual_edgeMetric_C_from_smooth_axis_entries
#print axioms actual_edgeMetric_component_derivative_read
#print axioms PhysicalGeodesicHistory.actual_normal_metric_uniform_operator_bounds
#print axioms actual_normal_Koszul_connection_operator_bound
end
end SAQG.Sections.Gravity.ReggeInterpolation
