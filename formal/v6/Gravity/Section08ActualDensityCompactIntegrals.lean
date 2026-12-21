import Gravity.Section08ActualNormalizedDensityOverlap
import Gravity.Section08PartitionContinuumRemainder

/-! All actual C² density integrands are integrable against the same
compact test even though scalar curvature is only taken in its regular
chart. Absolute Jacobians are the literal coordinate determinants. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Matrix MeasureTheory AffineStar
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem continuity_density_sum {I : Type} [Fintype I]
    {f : I→Coord→ℝ} {x : Coord} (h : ∀ i∈(Finset.univ : Finset I),ContinuousAt (f i) x) :
    ContinuousAt (fun y=>∑ i,f i y) x := tendsto_finsetSum Finset.univ h

private theorem directional_at_one (f : Coord→ℝ) (x a : Coord) (C : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (derivativeIn a f) x :=
  (C.fderiv_right (by norm_num)).clm_apply contDiffAt_const

private theorem second_directional_continuous (f : Coord→ℝ) (x a b : Coord)
    (C : ContDiffAt ℝ 2 f x) :
    ContinuousAt (derivativeIn a (derivativeIn b f)) x :=
  ((directional_at_one f x b C).fderiv_right (by norm_num : (0:ℕ∞ω)+1≤1)).continuousAt.clm_apply
    continuousAt_const

theorem actual_background_linearized_density_continuous (g : ComponentField)
    (x : Coord) (C : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) x) :
    ContinuousAt (backgroundLinearizedDensity g) x := by
  unfold backgroundLinearizedDensity classicalFlatScalar
  apply ContinuousAt.const_mul
  apply continuity_density_sum
  intro a _
  apply continuity_density_sum
  intro b _
  apply continuity_density_sum
  intro i _
  apply continuity_density_sum
  intro j _
  exact (second_directional_continuous _ x (axis a) (axis b) ((C i j).sub contDiffAt_const)).const_mul _

theorem actual_regular_curvature_density_continuous (g : ComponentField)
    (x : Coord) (C : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) x)
    (det : (asCoordinateMatrix g x).det≠0) :
    ContinuousAt (actualSmoothCoordinateCurvatureDensity g) x := by
  let U := fun y=>coordinateMetricInverse (g y)
  let P := actualFirstSpatialMetricJet g
  let Q := actualSecondSpatialMetricJet g
  have B (i j : Fin 4) := (C i j).differentiableAt (by decide)
  have u (i j : Fin 4) : ContinuousAt (fun y=>U y i j) x :=
    (real_coordinate_inverse_diff g x B det i j).continuousAt
  have v : ContinuousAt (fun y=>coordinateVolumeDensity (g y)) x :=
    ((real_coordinate_det_diff g x B).continuousAt.neg).sqrt
  have p (a i j : Fin 4) : ContinuousAt (fun y=>P y a i j) x :=
    (directional_at_one _ x (axis a) (C i j)).continuousAt
  have q (a b i j : Fin 4) : ContinuousAt (fun y=>Q y a b i j) x :=
    second_directional_continuous _ x (axis a) (axis b) (C i j)
  have low (l i j : Fin 4) : ContinuousAt (fun y=>loweredFirstConnection (P y) l i j) x :=
    (((p i l j).add (p j l i)).sub (p l i j)).div_const 2
  have high (k i j : Fin 4) : ContinuousAt (fun y=>raisedConnection (U y) (P y) k i j) x :=
    continuity_density_sum (fun l _=>(u k l).mul (low l i j))
  have low2 (d l i j : Fin 4) : ContinuousAt (fun y=>loweredFirstConnection (Q y d) l i j) x :=
    (((q d i l j).add (q d j l i)).sub (q d l i j)).div_const 2
  have high2 (d k i j : Fin 4) : ContinuousAt (fun y=>raisedConnection (U y) (Q y d) k i j) x :=
    continuity_density_sum (fun l _=>(u k l).mul (low2 d l i j))
  have iv (d k l : Fin 4) : ContinuousAt (fun y=>inverseFirstVariation (U y) (P y) d k l) x :=
    (continuity_density_sum (fun i _=>continuity_density_sum (fun j _=>((u k i).mul (p d i j)).mul (u j l)))).neg
  have qp (d k i j : Fin 4) : ContinuousAt (fun y=>connectionQuadraticPart (U y) (P y) d k i j) x :=
    continuity_density_sum (fun l _=>(iv d k l).mul (low l i j))
  have lin (i j : Fin 4) : ContinuousAt (fun y=>linearRicci (U y) (Q y) i j) x :=
    continuity_density_sum (fun k _=>(high2 k k i j).sub (high2 j k i k))
  have quad (i j : Fin 4) : ContinuousAt (fun y=>quadraticRicci (U y) (P y) i j) x :=
    continuity_density_sum (fun k _=>
      ((qp k k i j).sub (qp j k i k)).add
        (continuity_density_sum (fun l _=>((high k k l).mul (high l i j)).sub ((high k j l).mul (high l i k)))))
  change ContinuousAt (fun y=>smoothScalarDensity (coordinateVolumeDensity (g y)) (U y) (P y) (Q y)) x
  exact continuity_density_sum (fun i _=>continuity_density_sum (fun j _=>(v.mul (u i j)).mul ((lin i j).add (quad i j))))

theorem actual_compact_test_times_locally_continuous_integrable
    (w f : Coord→ℝ) (cw : Continuous w) (kw : HasCompactSupport w)
    (cf : ∀ x∈tsupport w,ContinuousAt f x) : Integrable (fun x=>w x*f x) := by
  have C : Continuous (fun x=>w x*f x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases H : x∈tsupport w
    · exact cw.continuousAt.mul (cf x H)
    · have eq : (fun _ : Coord=>(0:ℝ))=ᶠ[𝓝 x](fun y=>w y*f y) := by
        filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds H] with y hy
        have z : w y=0 := not_ne_iff.mp (fun h=>hy (subset_tsupport w h))
        rw [z,zero_mul]
      exact continuousAt_const.congr eq
  exact C.integrable_of_hasCompactSupport kw.mul_right

theorem actual_coordinate_jacobian_continuous (Ψ : Coord→Coord)
    (C : ContDiff ℝ 2 Ψ) : Continuous (fun x=>|(fderiv ℝ Ψ x).det|) := by
  let M := fun x=>coordinateTransitionMatrix (fderiv ℝ Ψ x).toLinearMap
  have F (i j : Fin 4) : Continuous (fun x=>M x i j) :=
    (continuous_apply i).comp ((C.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have D : Continuous M := continuous_pi (fun i=>continuous_pi (F i))
  have E : (fun x=>|(fderiv ℝ Ψ x).det|)=(fun x=>|(M x).det|) := by
    funext x
    unfold M
    rw [coordinateTransitionMatrix_exact_basis,LinearMap.det_toMatrix]
  rw [E]
  exact D.matrix_det.abs

theorem actual_coordinate_axis_unit_le (i : Fin 4) : ‖axis i‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro j
  by_cases h : i=j <;> simp [axis,h]

theorem actual_measured_jacobian_bound_of_two (Ψ : Coord→Coord)
    (x : Coord) (h : ‖fderiv ℝ Ψ x‖≤2) : |(fderiv ℝ Ψ x).det|≤1536 := by
  let J := fderiv ℝ Ψ x
  let M := coordinateTransitionMatrix J.toLinearMap
  have E (i j : Fin 4) : |M i j|≤2 := by
    change |J (axis j) i|≤2
    rw [←Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans (((J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))).trans
      ((mul_le_mul_of_nonneg_left (actual_coordinate_axis_unit_le j) (by norm_num)).trans_eq (by ring)))
  have K := normal_metric_det_absolute_bound M 2 (by norm_num) E
  unfold M at K
  rw [coordinateTransitionMatrix_exact_basis,LinearMap.det_toMatrix] at K
  norm_num at K
  exact K

#print axioms actual_regular_curvature_density_continuous
#print axioms actual_background_linearized_density_continuous
#print axioms actual_compact_test_times_locally_continuous_integrable
#print axioms actual_coordinate_jacobian_continuous
#print axioms actual_measured_jacobian_bound_of_two
end
end SAQG.Sections.Gravity.ReggeInterpolation
